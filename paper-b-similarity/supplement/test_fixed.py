"""Independent enumeration, checks of the coordinate formula and exact inverse examples."""
from fractions import Fraction as F
from itertools import product, combinations
from pathlib import Path
from math import sqrt,dist
import json
from fixed import solve

def graph(n):
    return [(i,(i+1)%n) for i in range(n)]

def layout(n,edges,t=(F(1,2),F(1)),depth=1):
    assert all(1<=len(e)<=3 and len(set(e))==len(e) and min(e)>=0 and max(e)<n for e in edges)
    x=[[6*int(i==j) for j in range(n) for _ in range(2)]+[0,0] for i in range(n)]
    q=[[2*int(j in e) for j in range(n) for _ in range(2)]+{1:[8,5],2:[9,0],3:[8,3]}[len(e)]
       for e in edges+[(0,)]]
    D=[[0 if i==j else 12 for j in range(n)] for i in range(n)]
    d=[[11 if i in e else 13 for i in range(n)] for e in edges+[(0,)]]
    def squared(a,b):return sum((u-v)**2 for u,v in zip(a,b))
    assert D and all(squared(a,b)==D[i][j]**2 for i,a in enumerate(x) for j,b in enumerate(x))
    assert all(squared(a,b)==d[i][j]**2 for i,a in enumerate(q) for j,b in enumerate(x))
    return dict(train=D,cross=d,t=t,H=1,w=[[-u*depth for u in t] for e in edges]+[[0]*len(t)])

def colour(n,edges,k):
    return any(all(len({c[i] for i in e})>=2 for e in edges) for c in product(range(k),repeat=n))

def files():
    fano=[tuple((i+j)%7 for j in [0,1,3]) for i in range(7)]
    cases={'cycle':(5,graph(5),False),'path':(5,graph(5)[:-1],True),
         'fano':(7,fano,False),'fano_removed':(7,fano[:-1],True)}
    for name,(n,edges,yes) in cases.items():
        a=layout(n,edges)
        assert colour(n,edges,2)==yes
        r=solve(a)
        assert r['status']==('sat' if yes else 'unsat')
        print(name,r['status'],'colour enumeration agrees')
        for ext,obj in [('',a),('_result',r)]:
            Path(name+ext+'.json').write_text(json.dumps(obj,default=str,indent=2)+'\n')
        if not yes:
            assert all(colour(n,edges[:i]+edges[i+1:],2) for i in range(len(edges)))
            assert colour(n,edges,3)
    absolute=layout(3,graph(3),t=[F(1,3),F(1)])
    absolute['absolute']=True
    absolute['w']=[[11-u*j for u in absolute['t']] for j in [F(1,3),F(2,3),1,0]]
    assert solve(absolute)['status']=='sat'
    absolute['w'][0][0]+=F(1,500)
    assert solve(absolute)['status']=='unsat'
    print('PASS absolute rational table and a perturbation by 1/500')

def exhaustive():
    # Every nonempty graph on four named vertices. Solve on the full distance input.
    n=4
    universe=list(combinations(range(n),2))
    for mask in range(1,1<<len(universe)):
        edges=[e for i,e in enumerate(universe) if (mask>>i)&1]
        assert (solve(layout(n,edges,t=[1]))['status']=='sat')==colour(n,edges,2)
    print('PASS all 63 nonempty labelled graphs on four vertices against the inverse solver')
    # No use of the scalar spread formula to compute objective values.
    n=5
    universe=list(combinations(range(n),3))
    d=layout(n,universe,t=[1])['cross'][:-1]
    def radius(row,y):
        return (min(a+b for a,b in zip(row,y))-max(b-a for a,b in zip(row,y)))/2
    thresholds=[set() for _ in range(2)]
    for j,levels in enumerate([[-1,1],[-1,0,1]]):
        for y in product(levels,repeat=n):
            valid=sum(1<<i for i,row in enumerate(d) if radius(row,y)<=10+j/2)
            thresholds[j].add(valid)
    for mask in range(1,1024):
        edges=[e for i,e in enumerate(universe) if mask>>i&1]
        for j in (0,1):
            assert any(mask & bits==mask for bits in thresholds[j])==colour(n,edges,j+2)
    print('PASS all 1023 nonempty triple systems on five vertices at two thresholds')

def extra():
    for n in (3,5,7,9):
        e=graph(n)
        wheel=e+[(n,i) for i in range(n)]
        assert not colour(n,e,2) and not colour(n+1,wheel,3)
        for graph_,k,v in [(e,2,n),(wheel,3,n+1)]:
            for i in range(len(graph_)):
                assert colour(v,graph_[:i]+graph_[i+1:],k)
        a=(n-1)//2
        y=[F(2*((i*a)%n),n) for i in range(n)]
        assert max(abs(abs(y[u]-y[v])/2-F(1,2)) for u,v in e)==F(1,2*n)
    print('PASS odd cycles and wheels for rim sizes 3, 5, 7, 9 with every deletion')
    y=[(0,0),(2,0),(1,sqrt(3))]
    for i,j in graph(3):
        u,v=y[i],y[j]
        l=dist(u,v)
        cen=[(a+b)/2 for a,b in zip(u,v)]
        h=sqrt(121-l*l/4)
        pts=[[cen[0]+s*h*(u[1]-v[1])/l,cen[1]-s*h*(u[0]-v[0])/l] for s in [-1,1]]
        assert all(abs(dist(z,w)-11)<1e-10 for z in pts for w in (u,v))
        assert all(dist(z,w)<=13 for z in pts for w in y)
        assert abs(dist(*pts)**2/4-120)<1e-9
    print('PASS numerical antipodes for all three edges of an equilateral output triangle')

if __name__=='__main__':
    files()
    exhaustive()
    extra()
