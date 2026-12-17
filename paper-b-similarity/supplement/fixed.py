"""Exact scalar inverse decision for a rational fixed layout (paper Theorem 9).
Usage: python3 fixed.py cycle.json [--emit]
The optional --emit writes a portable SMT-LIB problem without invoking Z3.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import ctypes as c, ctypes.util, json, re, sys

def fields(data):
    D,d,w=([[F(x) for x in row] for row in data[key]] for key in ['train','cross','w'])
    H=F(data['H'])
    t=list(map(F,data['t']))
    n=len(D)
    if (H<0 or not n or not t or min(t)<=0 or not w or len(w)!=len(d)
        or any(len(row)!=n or min(row)<0 for row in D+d)
        or any(len(row)!=len(t) for row in w)):
        raise ValueError('Check the distances, dimensions, positive t and nonnegative H.')
    for i in range(n):
        for j in range(n):
            if (D[i][i]!=0 or D[i][j]!=D[j][i] or
                any(not abs(v[i]-v[j])<=D[i][j]<=v[i]+v[j] for v in D+d)):
                raise ValueError('Not distances on a common pseudometric space.')
    return D,d,w,H,t,data.get('absolute',False)

def num(x):
    x=F(x)
    if x<0: return '(- '+num(-x)+')'
    return str(x.numerator) if x.denominator==1 else f'(/ {x.numerator} {x.denominator})'

def encode(data):
    D,d,w,H,t,absolute=fields(data)
    n=len(D)
    names=[f'y{i}' for i in range(n)]+[f'b{j}' for j in range(len(t))]
    out=['(set-logic QF_LRA)']+[f'(declare-const {name} Real)' for name in names]
    def add(s):out.append('(assert '+s+')')
    add('(= y0 0)')
    for i,h in product(range(n),repeat=2):
        add(f'(<= (- y{h} y{i}) {num(min(2*H,D[i][h]/max(t)))})')
    for j,u in enumerate(t):
        if absolute: add(f'(= b{j} 0)')
        for g,row in enumerate(d):
            # Each slack is the left side after moving the target to the other side.
            hits=[]
            for i,h in product(range(n),repeat=2):
                f=f'(+ {num(row[i]+row[h]-2*w[g][j])} (* 2 b{j}) (* {num(u)} (- y{i} y{h})))'
                add(f'(>= {f} 0)')
                hits.append(f'(= {f} 0)')
            add('(or '+' '.join(hits)+')')
    return '\n'.join(out+['(check-sat)'])+'\n', names

def parse_values(raw):
    tokens=iter(re.findall(r'\(|\)|[^\s()]+',raw))
    def read(tok):
        if tok!='(':return tok
        row=[]
        for t in tokens:
            if t==')':return row
            row.append(read(t))
        raise ValueError('Truncated solver output')
    def number(x):
        if isinstance(x,str):return F(x)
        if x[0]=='-':return -number(x[1])
        if x[0]=='/':return number(x[1])/number(x[2])
        raise ValueError(x)
    return {k:number(v) for k,v in read(next(tokens))}

def z3_answer(problem,names):
    # Only generated QF_LRA constraints are passed to the solver.
    try:
        import z3
    except ImportError:
        pass
    else:
        s=z3.Solver()
        s.from_string(problem.replace('(check-sat)',''))
        result=s.check()
        if result==z3.unsat:return None
        if result!=z3.sat:raise RuntimeError(result)
        m=s.model()
        return {name:m.eval(z3.Real(name),model_completion=True).as_fraction() for name in names}
    path=ctypes.util.find_library('z3')
    if not path:raise RuntimeError('Install z3-solver or a system libz3.')
    z=c.CDLL(path)
    P=c.c_void_p
    for f,args,r in [('Z3_mk_config',[],P),('Z3_mk_context',[P],P),
          ('Z3_eval_smtlib2_string',[P,c.c_char_p],c.c_char_p),
          ('Z3_del_context',[P],None),('Z3_del_config',[P],None)]:
        fn=getattr(z,f)
        fn.argtypes=args
        fn.restype=r
    cfg=z.Z3_mk_config()
    ctx=z.Z3_mk_context(cfg)
    z.Z3_del_config(cfg)
    try:
        def ev(s):return z.Z3_eval_smtlib2_string(ctx,s.encode('ascii')).decode().strip()
        res=ev(problem)
        if res=='unsat':return None
        if res!='sat':raise RuntimeError(res)
        return parse_values(ev('(get-value ('+' '.join(names)+'))'))
    finally:z.Z3_del_context(ctx)

def solve(data):
    problem,names=encode(data)
    model=z3_answer(problem,names)
    if model is None:return {'status':'unsat'}
    D,d,w,H,t,absolute=fields(data)
    n=len(D)
    y=[model[f'y{i}'] for i in range(n)]
    b=[model[f'b{j}'] for j in range(len(t))]
    shift=(min(y)+max(y))/2
    y=[v-shift for v in y]
    valid=max(map(abs,y))<=H and all(max(t)*abs(y[i]-y[h])<=D[i][h]
                                    for i,h in product(range(n),repeat=2))
    # Verify by the original forward envelopes, independent of the contact encoding.
    def radius(row,u):
        return (min(u*v+s for s,v in zip(row,y))-max(u*v-s for s,v in zip(row,y)))/2
    r=[[radius(row,u) for u in t] for row in d]
    if not valid or (absolute and any(b)) or any(r[g][j]!=w[g][j]-b[j]
                    for g,j in product(range(len(w)),range(len(t)))):
        raise ArithmeticError('The model did not pass the exact forward check.')
    return dict(status='sat',labels=y,offsets=b,normalized_radii=r,checked=True)

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text(),parse_float=F)
    if '--emit' in sys.argv:print(encode(data)[0],end='')
    else:print(json.dumps(solve(data),default=str,indent=2))
