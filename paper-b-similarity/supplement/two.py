"""Two strictly negative gap values. Exact decision and loss under subdivision."""
from fractions import Fraction as F
from grid import K4,check,decide,colour,unit_steps
import json
from pathlib import Path

def pair_routes(paths,scale,constant=False):
    c=colour(paths) if not constant else None
    vals,edges={},[]
    for path in paths:
        pts=unit_steps([(scale*x,scale*y) for x,y in path])
        s=(len(pts)-3)//2
        assert len(pts)==2*s+3 and s>=0
        if constant:
            assert s>0
            labels=[1,0,3]
            for i in range(1,s+1):
                v=F(3)-F(2*i,s)
                labels.extend([(labels[-1]+v)/2+3,v])
        elif c is not None:
            a,b=c[path[0]],c[path[-1]]
            z=next(i for i in range(7) if abs(a-i)==1 and abs(i-b)==3)
            labels=[a,z,b]+[b+3 if b<=3 else b-3,b]*s
        else:labels=[0]*len(pts)
        for i,(p,t) in enumerate(zip(pts,labels)):
            if p in vals:assert vals[p]==t and i in (0,len(pts)-1)
            vals[p]=t
            if i:edges.append((pts[i-1],p,1 if i==1 else 3))
    sites=sorted(vals)
    ids={p:i for i,p in enumerate(sites)}
    r=max(sites)
    return dict(sites=[[22*x,22*y] for x,y in sites],reference=[22*r[0]+11,22*r[1]],
        queries=[dict(ij=[ids[p],ids[q]],midpoint=[11*(x+y) for x,y in zip(p,q)],weight=w)
                  for p,q,w in edges],labels=[str(vals[p]) for p in sites])

def test():
    for mask in range(1,64):
        p=[e for i,e in enumerate(K4) if mask>>i&1]
        yes=colour(p) is not None
        obj=pair_routes(p,1)
        if yes:assert check(obj)==0
        assert decide(obj,'exact')==yes
    print('PASS two targets on all 63 nonempty subgraphs of the routed K4')
    for s in [2,3,6,11]:
        obj=pair_routes(K4,s,True)
        err=check(obj)
        assert err==F(1,2*(s-1))
        print('K4 scale',s,'witness discrepancy',err)
        if s==11:
            assert decide(obj,'strict')
            Path('two_targets.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
if __name__=='__main__':test()
