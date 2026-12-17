"""Two distances only. Orthogonal paths with a three-square check at each port."""
from fractions import Fraction as F
from grid import K4,check,colour,unit_steps
from zones import feasible as decide
import json
from pathlib import Path

# Port T, followed by A P B U X V Y R as in Slots.lean
SLOTS=[(4,0),(4,1),(4,2),(5,2),(3,1),(3,2),(5,3),(4,3),(5,1)]
EDGES=[(0,1,1),(2,1,1),(1,4,1),(4,5,1),(2,5,3),(2,3,1),(3,6,1),(6,7,1),
       (2,7,3),(3,8,1),(1,8,3)]
def tile(z,sharp):
    if sharp:
        assert z in (18,24)
        vals=[18,26,20,14,34,42,7,0,6]
        return vals if z==18 else [42-v for v in vals]
    assert z in (1,3,5)
    return [z,2,3,4,1,0,5,6,5] if z!=5 else [z,4,3,2,5,6,1,0,1]

def arm(z,sharp):
    if sharp:
        return [18,40,20,42,21] if z==18 else [24,2,22,0,21]
    k={1:4,3:0,5:2}[z]
    return [z,k,z,k,z]

def switch(i,j,sharp):
    if sharp:return [18,38,16,8,28,6,26,4,24]
    m=next(v for v in range(7) if abs(v-i)==1 and abs(v-j)==3)
    return arm(i,False)[:3]+[m]+arm(j,False)

def points(x,y,vert):
    return [(x+t,y+s-4) if vert else (x+s-4,y+t) for s,t in SLOTS]

def build(paths,sharp=False,choice=None,at=None):
    # Uses existing coarse grid paths of length at least two.
    colours=(choice or colour(paths)) if not sharp else None
    if not sharp and not colours:raise ValueError('a proper colouring is required')
    edges={}
    labels={}
    def put(p,t):
        if p in labels:assert labels[p]==t
        labels[p]=t
    def link(p,q,w):
        assert abs(p[0]-q[0])+abs(p[1]-q[1])==1 and w in (1,3)
        pair=tuple(sorted((p,q)))
        assert pair not in edges
        edges[pair]=w
    for idx,path in enumerate(paths):
        pts=unit_steps([(8*x,8*y) for x,y in path])
        j=8 if at is None else 8*at[idx]
        assert 8<=j<=len(pts)-9
        L,R=(18,24) if sharp else (colours[path[0]],colours[path[-1]])
        sw=switch(L,R,sharp)
        for k,p in enumerate(pts):
            if k:link(pts[k-1],p,1 if k==j-1 else 3)
            if p in labels:assert k in (0,len(pts)-1)
            if j-4<=k<=j+4:put(p,sw[k-j+4])
            else:put(p,arm(L if k<j else R,sharp)[abs(k%8-4)])
        for k in range(4,len(pts),8):
            x,y=pts[k]
            patch=points(x,y,pts[k-1][0]==x)
            assert patch[0]==(x,y)
            vals=tile(labels[x,y],sharp)
            for p,t in zip(patch[1:],vals[1:]):
                assert p not in labels
                put(p,t)
            for i,l,w in EDGES:link(patch[i],patch[l],w)
    sites=sorted(labels)
    ids={p:i for i,p in enumerate(sites)}
    r=sites[-1]
    return dict(sites=[[22*x,22*y] for x,y in sites],
        reference=[22*r[0]+11,22*r[1]],
        queries=[dict(ij=[ids[p],ids[q]],midpoint=[11*(x+y) for x,y in zip(p,q)],weight=w)
                 for (p,q),w in edges.items()],
        labels=[str(F(labels[p],7 if sharp else 1)) for p in sites])

def write_cases(decide=decide):
    for paths,name,sharp in [(K4,'corner_K4',True),(K4[:-1],'corner_minus',False)]:
        g=build(paths,sharp)
        assert {q['weight'] for q in g['queries']}=={1,3}
        e=check(g)
        assert e==(F(1,14) if sharp else 0)
        print(name,len(g['sites']),'sites',len(g['queries']),'queries, witness discrepancy',e,flush=True)
        Path(name+'.json').write_text(json.dumps(g,separators=(',',':'))+'\n')
        for mode in ['exact','strict','closed']:
            ok=decide(g,mode)
            print(name,mode,'sat' if ok else 'unsat',flush=True)
            assert ok==(not sharp or mode=='closed')
if __name__=='__main__':
    import sys
    if '--z3' in sys.argv:
        from grid import decide as solver
        write_cases(solver)
    else:write_cases()
