"""Construct planar recovery instances and check their exact rational witnesses.

Coordinates in the routing code are integral lattice indices. JSON stores
actual input coordinates, 22 times the indices. Weight w gives target -w/2.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from fixed import z3_answer
import json

A,B,C,D=(0,2),(2,0),(4,2),(2,2)
K4=[[A,(0,0),B],[B,(4,0),C],[A,(0,4),(4,4),C],[A,D],[B,D],[C,D]]
def unit_steps(path):
    out=[path[0]]
    for (x,y),(u,v) in zip(path,path[1:]):
        assert (x==u)!=(y==v)
        n=abs(x-u)+abs(y-v)
        out.extend((x+i*(u-x)//n,y+i*(v-y)//n) for i in range(1,n+1))
    return out

def colour(paths):
    points=sorted({p[i] for p in paths for i in (0,-1)})
    for t in product([1,3,5],repeat=len(points)):
        c=dict(zip(points,t))
        if all(c[p[0]]!=c[p[-1]] for p in paths):return c
    return None

def build(paths,sharp=False):
    # Each polyline has at least two unit edges and only endpoints are shared.
    c=colour(paths) if not sharp else None
    if not sharp and not c:raise ValueError('No colouring for the exact construction')
    weights={}
    height={}
    def put(p,t):
        if p in height:assert height[p]==t
        height[p]=t
    def link(p,q,w):
        assert abs(p[0]-q[0])+abs(p[1]-q[1])==1
        key=tuple(sorted([p,q]))
        assert key not in weights
        weights[key]=w
    def arm(z):
        if sharp:return [18,19,20,21,21] if z==18 else [24,23,22,21,21]
        return [z]*5
    def guard(z):
        if sharp:return {18:[18,26,41,0],24:[24,16,1,42]}[z]
        return {1:[1,2,0,6],3:[3,2,0,6],5:[5,4,6,0]}[z]
    for path in paths:
        coarse=unit_steps(path)
        assert len(coarse)>=3
        pts=unit_steps([(8*x,8*y) for x,y in path])
        j=8 # the first interior junction
        L,R=(18,24) if sharp else (c[path[0]],c[path[-1]])
        b=next(i for i in range(7) if abs(i-L)==1 and abs(i-R)==3) if not sharp else 7
        sw=[18,17,16,15,7,27,26,25,24] if sharp else [L]*4+[b]+[R]*4
        for k,p in enumerate(pts):
            if k: link(pts[k-1],p,{j:1,j+1:3}.get(k,0))
            if j-4<=k<=j+4:put(p,sw[k-(j-4)])
            else:put(p,arm(L if k<j else R)[abs(k%8-4)])
        for k in range(4,len(pts),8):
            x,y=pts[k]
            dx,dy=(1,0) if pts[k-1][0]==x else (0,1)
            z=guard(height[x,y])
            for i,w in enumerate([1,2,6],1):
                p=(x+dx*i,y+dy*i)
                assert p not in height
                put(p,z[i])
                link((p[0]-dx,p[1]-dy),p,w)
    sites=sorted(height)
    ids={p:i for i,p in enumerate(sites)}
    ref=max(sites)
    return dict(sites=[[22*x,22*y] for x,y in sites],
        reference=[22*ref[0]+11,22*ref[1]],
        queries=[dict(ij=[ids[p],ids[q]],midpoint=[11*(x+y) for x,y in zip(p,q)],weight=w)
                  for (p,q),w in weights.items()],
        labels=[str(F(height[p],7 if sharp else 1)) for p in sites])

def check(g):
    sites=g['sites']
    y=list(map(F,g['labels']))
    assert len(y)==len(sites)==len(set(map(tuple,sites)))
    assert all(x%22==z%22==0 for x,z in sites) and min(y)>=0 and max(y)<=6
    def radius(q,expected=None):
        a,b=q
        sq=[(x-a)**2+(z-b)**2 for x,z in sites]
        active=[i for i,s in enumerate(sq) if s==121]
        if expected is None:assert len(active)==1
        else:assert sorted(expected)==active
        assert all(s==121 or s>=289 for s in sq)
        # Inactive distances are at least 17. Neither envelope can be improved.
        return (min(y[i]+11 for i in active)-max(y[i]-11 for i in active))/2
    r=radius(g['reference'])
    return max(abs(radius(q['midpoint'],q['ij'])-r+F(q['weight'],2)) for q in g['queries'])

def decide(g,mode):
    # No graph colouring, branch rules or witnesses are supplied to Z3.
    # Scale all heights by 7 for integral difference bounds.
    vs=[f'x{i}' for i in range(len(g['sites']))]
    lines=['(set-logic QF_LRA)']
    for x in vs:
        lines+= [f'(declare-const {x} Real)',f'(assert (and (<= 0 {x}) (<= {x} 42)))']
    assert mode in ('exact','strict','closed')
    for q in g['queries']:
        i,j=q['ij']
        z=q['weight']*7
        def test(a,b):
            if mode=='exact':return f'(= (- {a} {b}) {z})'
            op='<' if mode=='strict' else '<='
            return f'(and ({op} {z-1} (- {a} {b})) ({op} (- {a} {b}) {z+1}))'
        lines.append(f'(assert (or {test(vs[i],vs[j])} {test(vs[j],vs[i])}))')
    problem='\n'.join(lines+['(check-sat)'])+'\n'
    model=z3_answer(problem,vs)
    if model is None:return False
    e=check(dict(g,labels=[model[x]/7 for x in vs]))
    assert {'exact':e==0,'strict':e<F(1,14),'closed':e<=F(1,14)}[mode]
    return True

def save():
    for paths,name,sharp in [(K4,'K4',True),(K4[:-1],'K4minus',False)]:
        obj=build(paths,sharp)
        print(name,len(obj['sites']),'sites',len(obj['queries']),'requests, witness error',check(obj))
        Path(name+'.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
        for mode in ['exact','strict','closed']:
            ok=decide(obj,mode)
            print(mode,'sat' if ok else 'unsat',flush=True)
            assert ok==(mode=='closed' or not sharp)

if __name__=='__main__':save()
