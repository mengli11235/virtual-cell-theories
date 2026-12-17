"""Check the geometry, target alphabet and exact error, including off-centre queries."""
from fractions import Fraction as F
from corners import build,check,colour,unit_steps,K4
from zones import feasible
import json
from pathlib import Path
from itertools import product

def shifted(g,c):
    # Use quarter units for all coordinates. Each query moves toward its first endpoint.
    y=[F(f) for f in g['labels']]
    sites=g['sites']
    def gap(q,ij):
        a,b=sites[ij[0]]
        px,py=q
        ux=4*px+(a-px)//11
        uy=4*py+(b-py)//11
        d2=[(4*x-ux)**2+(4*z-uy)**2 for x,z in sites]
        assert d2[ij[0]]==43**2 and d2[ij[1]]==45**2
        assert sum(d<68**2 for d in d2)==2
        i,j=ij
        # Direct upper and lower envelopes, without the collapsed length formula.
        return (min(y[i]+F(43,4),y[j]+F(45,4))-max(y[i]-F(43,4),y[j]-F(45,4)))/2
    a,b=g['reference']
    r=[(4*x-(4*a-int(4*c)))**2+(4*z-4*b)**2 for x,z in sites]
    assert sorted(r)[0]==(44-4*c)**2 and sorted(r)[1]>=68**2
    return max(abs(gap(q['midpoint'],q['ij'])-(11-c)-(c-F(q['weight'],2)))
               for q in g['queries'])

def go():
    for mask in range(1,64):
        p=[e for i,e in enumerate(K4) if mask>>i&1]
        yes=colour(p) is not None
        g=build(p,sharp=True)
        assert {q['weight'] for q in g['queries']}=={1,3}
        assert check(g)==F(1,14)
        if yes:assert check(build(p))==0
        for mode in ('exact','strict','closed'):
            assert feasible(g,mode)==(yes or mode=='closed')
    print('PASS all 63 nonempty routed K4 subgraphs with 189 exact real feasibility tests')
    for p in (K4,K4[:-1]):
        for scale in (1,2,3):
            paths=[[(i*scale,j*scale) for i,j in e] for e in p]
            # Place the switch at the last interior junction, including turns.
            switches=[len(unit_steps(e))-2 for e in paths]
            g=build(paths,sharp=p==K4,at=switches)
            assert feasible(g,'strict')==(p!=K4)
            expected=F(1,14) if p==K4 else 0
            assert check(g)==expected
            for c in [F(0),F(1,4)]: assert shifted(g,c)==expected
            print('PASS scale',scale,len(g['sites']),'sites',len(g['queries']),'queries, shifted witness',expected)
    for e in (K4,K4[:-1]):
        for x,y,t in product((-1,1),(-1,1),(False,True)):
            path=[[(x*j,y*i) if t else (x*i,y*j) for i,j in reversed(p)] for p in e]
            g=build(path,sharp=e==K4)
            assert check(g)==(F(1,14) if e==K4 else 0)
    print('PASS reflections, coordinate transposition and reversed edge directions')
    for f in ('corner_K4.json','corner_minus.json'):
        g=json.loads(Path(f).read_text())
        assert shifted(g,F(1,4))==check(g)
    print('PASS distance ties removed and shared nearest distance 43/4')
if __name__=='__main__':go()
