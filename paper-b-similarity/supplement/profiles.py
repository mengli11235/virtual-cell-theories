"""Exact inverse cost and synthesis for normalized radius tables.
Use python3 profiles.py joint.json or python3 profiles.py alternating.json.
No external libraries are needed. Plane heights are supplied as radicands.
"""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json
import sys

def increments(s):
    return [b-a for a,b in zip(s,s[1:])]

def jumps(s):
    return increments([F(0),*s,F(0)])

def slopes(t,w):
    return [[a/b for a,b in zip(increments(row),increments(t))] for row in w]

def cost(s):
    return sum(max(col) for col in zip(*(jumps(row) for row in s)))

def inputs(data):
    t=list(map(F,data['t']))
    w=[list(map(F,row)) for row in data['w']]
    if len(t)<2 or t!=sorted(set(t)) or t[0]<=0 or t[-1]>1:
        raise ValueError("Reciprocal parameters must be strictly increasing in (0,1].")
    if not w or any(len(row)!=len(t) for row in w):
        raise ValueError("Provide one or more complete rows of normalized scores.")
    return t,w

def build(t,w,*,anchored=False):
    s=slopes(t,w)
    m,k=len(w),len(t)-1
    H=cost(s)
    P=max((cost([s[a],s[b]]) for a,b in combinations(range(m),2)),default=F(0))
    p=[max(row[0] for row in s)]
    for i in range(1,k):
        p.append(p[-1]+max(row[i]-row[i-1] for row in s))
    base=[F(0)]
    for a,b in zip(p,increments(t)):
        base.append(base[-1]+a*b)
    c=[[u-v for u,v in zip(p,row)] for row in s]
    d=[[w[g][i]-base[i]+c[g][i]*t[i] for i in range(k)] for g in range(m)]
    # Add 1 to the minimal common intercept shift for strict d > c.
    if anchored:
        assert t[0]==0 and t[-1]==1
        shift=F(0)
        if any(row[-1]<base[-1] for row in w):
            raise ValueError("Nearest distances are too small for the requested table.")
    else:
        shift=1+max(c[g][i]-d[g][i] for g in range(m) for i in range(k))
    d=[[v+shift for v in row] for row in d]
    R=1+max(map(max,d))
    axis=[3*g*R for g in range(m)]
    table=[[w[g][i]-base[i]+shift for i in range(k+1)] for g in range(m)]
    records=[]
    for g in range(m):
        for i in range(k):
            a,b=d[g][i],c[g][i]
            for sign in [1,-1]:
                records.append(dict(group=g,segment=i,label=sign*b,d=a,
                    height_squared=a*a-b*b,axis=axis[g],line_site=axis[g]+sign*a,
                    lo=sign*b-H,hi=sign*b+H))
    return dict(H=H,P=P,slopes=s,correction_slopes=p,c=c,d=d,axis=axis,
                normalized_radii=table,records=records)

def nearest(t,w,rho):
    """Prescribed nearest distances in units with max(t) = 1."""
    rho=list(map(F,rho))
    if len(rho)!=len(w) or min(rho)<0 or t[-1]!=1:
        raise ValueError("Supply one nonnegative distance per row and end at t=1.")
    tau=[F(0)]+t
    u=[[r]+row for r,row in zip(rho,w)]
    out=build(tau,u,anchored=True)
    assert list(map(min,out["d"]))==rho
    out["drops"]=[r-row[-1] for r,row in zip(rho,out["normalized_radii"])]
    return verify(tau,u,out)

def verify(t,w,out):
    # Recompute both envelopes from the constructed records. Euclidean
    # off-axis distances have a rigorous lower bound from vertical separation.
    from math import hypot,sqrt,isclose
    H=out['H']
    R=1+max(map(max,out['d']))
    assert 0<=out['P']<=H<=min(len(w)-1,len(t)-1)*out['P']
    assert max(abs(r['label']) for r in out['records'])==H
    for g,axis in enumerate(out['axis']):
        for j,u in enumerate(t):
            upper,lower,plane,cert=[],[],[],[]
            for r in out['records']:
                y=r['label']
                assert r['lo']<=0<=r['hi']
                h=r['height_squared']
                assert h>=0 and h+y*y==r['d']**2
                l=abs(axis-r['line_site'])
                upper.append(l+r['hi']*u)
                lower.append(-l+r['lo']*u)
                if r['group']==g:
                    dx=r['d']
                else:
                    dx=abs(r['axis']-axis)-r['d']
                    assert dx>=2*R
                cert.append(dx-abs(y)*u)
                plane.append(hypot(float(y),float(r['axis']-axis)+sqrt(float(h)))+float(y*u))
            v=out['normalized_radii'][g][j]
            assert min(cert)==v and (min(upper)-max(lower))/2==v+H*u
            assert isclose(min(plane),float(v),abs_tol=1e-9,rel_tol=1e-10)
            assert v-out['normalized_radii'][0][j]==w[g][j]-w[0][j]
    return out

if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8'),parse_float=F)
    t,w=inputs(data)
    result=nearest(t,w,data["rho"]) if "rho" in data else verify(t,w,build(t,w))
    print(json.dumps(result,default=str,indent=2))
