"""Independent finite comparisons for the plane, the sharp gap and the line."""
from itertools import product
from fractions import Fraction as F
from grid import K4,build,check,decide,colour,save

def walk(weights,B):
    # Given integral lengths and cap, flooring preserves every exact length.
    poss=set(range(B+1))
    for w in weights:
        poss={j for i in poss for j in (i+w,i-w) if 0<=j<=B}
    return bool(poss)

def line():
    count=0
    for n in range(1,7):
        for seq in product(range(1,5),repeat=n):
            S=sum(seq)
            yes=any(sum(t)==0 for t in product(*[(-a,a) for a in seq]))
            assert walk([2*S,S,*seq,S,2*S],2*S)==yes
            count+=1
    print('PASS',count,'ordered lists, signed partition vs bounded path dynamic program')
    # Exact attainable endpoints for arithmetic input with a fixed cap.
    assert walk([14,7,2,2,3,7,14],14)==False
    assert walk([16,8,2,2,4,8,16],16)==True

def all_subgraphs():
    for mask in range(1,64):
        p=[edge for i,edge in enumerate(K4) if mask>>i&1]
        yes=colour(p) is not None
        g=build(p,sharp=True)
        assert check(g)==F(1,14)
        if yes:assert check(build(p))==0
        assert decide(g,'exact')==yes
        assert decide(g,'strict')==yes
        assert decide(g,'closed')
    print('PASS 63 routed subgraphs of K4, three real feasibility checks each')
    # A padded drawing has larger segments, turns and longer sequences of equalities.
    for s in [2,3]:
        big=[[(s*x,s*y) for x,y in edge] for edge in K4]
        g=build(big,True)
        assert check(g)==F(1,14) and not decide(g,'strict')
        assert check(build(big[:-1]))==0
        print('PASS padded K4 scale',s,len(g['sites']),'sites, strict bound infeasible')
if __name__=='__main__':
    save()
    line()
    all_subgraphs()
