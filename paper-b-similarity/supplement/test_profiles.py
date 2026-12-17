from profiles import F,slopes,cost,inputs,verify,build,increments,jumps
from itertools import product
from pathlib import Path
from random import Random
import json

def run(t,w):
    return verify(t,w,build(t,w))

rng=Random(872641)
for path in ['joint.json','alternating.json']:
    t,w=inputs(json.loads(Path(path).read_text()))
    result=run(t,w)
    print(path, 'joint',result['H'],'pairwise',result['P'])
    assert (result['H'],result['P'])==((2,1) if path=='joint.json' else (1,1))
for m in range(2,9):
    for k in range(1,9):
        t=[F(i+1,k+1) for i in range(k+1)]
        w=[[max(F(0),v-t[min(g,k)]) for v in t] for g in range(min(k,m-1))]
        w+=[[F(0)]*len(t)]*(m-len(w))
        d=run(t,w)
        assert (d['H'],d['P'])==(min(k,m-1),1)
print('PASS 56 sharp examples for the joint to pairwise factor')
for _ in range(100):
    m=rng.randint(2,4)
    k=rng.randint(1,4)
    t=[F(i,36) for i in sorted(rng.sample(range(1,37),k+1))]
    w=[[F(rng.randint(-8,8),rng.randint(1,8)) for i in t] for g in range(m)]
    s=slopes(t,w)
    z=run(t,w)
    best=max(sum(s[path[i]][i]-s[path[i+1]][i] for i in range(k))
             for path in product(range(m),repeat=k+1))
    assert z['H']==best
    offsets=[F(rng.randint(-6,6)) for i in t]
    assert cost(slopes(t,[[a+b for a,b in zip(row,offsets)] for row in w]))==best
print('PASS 100 finite tables checked by exhaustive path maximization and column shifts')
for k in range(1,15):
    t=[F(1,2**i) for i in reversed(range(k+1))]
    w=[[F((-1)**j,3*k)*u for j,u in enumerate(t)],[F(0)]*len(t)]
    assert run(t,w)['H']==1
print('PASS 14 geometric grids, optimal alternating margin 1/(3k) at H=1')

from profiles import nearest
for _ in range(100):
    k=rng.randint(1,6)
    t=[F(i,33) for i in sorted(rng.sample(range(1,33),k))]+[F(1)]
    b=[F(1)]+[(x+y)/(y-x) for x,y in zip(t,t[1:])]
    q=(1+sum((1-u)*(v+l) for u,v,l in zip([F(0)]+t,b,[F(0)]+b)))/2
    h,rho=F(rng.randint(1,9)),F(rng.randint(1,9))
    gamma=min(h/sum(b),rho/q)
    w=[[F((-1)**i)*gamma*u for i,u in enumerate(t)],[F(0)]*len(t)]
    d=nearest(t,w,[rho,rho])
    assert d["H"]==sum(b)*gamma<=h
    assert max(d["drops"])==q*gamma<=rho
    assert max(d["drops"])==rho or d["H"]==h
    # Decreasing distance past the exact threshold must violate feasibility.
    try:
        nearest(t,w,[q*gamma*F(999,1000)]*2)
    except ValueError:
        pass
    else:
        raise AssertionError("Threshold failure")
print('PASS 100 grids with prescribed nearest distances and exact threshold checks')
t=[F(1,4),F(1,2),F(1)]
w=[[F(0)]*3,[F(1)]*3]
assert run(t,w)["H"]==0
assert nearest(t,w,[4,4])["drops"]==[4,3]
print('PASS constant normalized gap A=1, t0=1/4, nearest distances 4 and 4')
