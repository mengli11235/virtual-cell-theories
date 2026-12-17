"""Exact projection of finite unions of real difference constraints.

For X_i = 7 y_i, a code 2*c means X_i - X_j <= c.
Code 2*c-1 means X_i - X_j < c. Matrix index 0 is the constant zero.
Strict bounds propagate through addition. All arithmetic is integral.
"""
from functools import lru_cache
from itertools import product,count

def add(a,b):
    return a+b+(a&b&1)

def close(m):
    n=len(m)
    for k in range(n):
        for i in range(n):
            if i==k:continue
            a=m[i][k]
            for j in range(n):
                u=add(a,m[k][j])
                if u<m[i][j]:m[i][j]=u
            if m[i][i]<0:return False
    return True

def minimize(zones):
    # A zone is redundant when another permits every one of its differences.
    out=[]
    for z in sorted(zones,key=sum,reverse=True):
        if not any(all(i<=j for i,j in zip(z,w)) for w in out):
            out.append(z)
    return tuple(out)

@lru_cache(maxsize=50000)
def project(k,factors):
    # Eliminate local variable 1. Index 0 stays in every scope.
    n=k+2
    base=[[0 if i==j or i==0 else 84 for j in range(n)] for i in range(n)]
    keep=[0]+list(range(2,n))
    out=set()
    for choices in product(*(zs for _,zs in factors)):
        m=[r.copy() for r in base]
        for (idx,_),z in zip(factors,choices):
            positions=(0,)+idx
            it=iter(z)
            for i in positions:
                for j in positions:
                    c=next(it)
                    if c<m[i][j]:m[i][j]=c
        if close(m):
            out.add(tuple(m[i][j] for i in keep for j in keep))
    return minimize(out)

def edge(w,mode):
    r={'exact':0,'strict':1,'closed':2}[mode]
    c=14*w
    # Both signs, along with 0 <= X <= 42.
    return ((0,0,0,84,0,c+r,84,-c+r,0),(0,0,0,84,0,-c+r,84,c+r,0))

def feasible(g,mode,stats=None):
    n=len(g['sites'])
    incidence={i:set() for i in range(n)}
    factors={}
    serial=count()
    def insert(scope,zones):
        h=next(serial)
        factors[h]=(scope,zones)
        for i in scope:incidence[i].add(h)
    for q in g['queries']:
        insert(tuple(q['ij']),edge(q['weight'],mode))
    # A small fill-in heuristic is useful on the square attachments.
    def neighbours(i):
        return set().union(*(factors[h][0] for h in incidence[i]))-{i}
    def score(i):
        adj=neighbours(i)
        return (len(adj),sum(len(factors[h][1]) for h in incidence[i]),i)
    scores={i:score(i) for i in incidence}
    while incidence:
        i=min(scores,key=scores.get)
        other=tuple(sorted(neighbours(i)))
        index={p:k+1 for k,p in enumerate((i,)+other)}
        jobs=[]
        for h in list(incidence[i]):
            scope,z=factors.pop(h)
            jobs.append((tuple(index[p] for p in scope),z))
            for p in scope:incidence[p].remove(h)
        del scores[i],incidence[i]
        result=project(len(other),tuple(sorted(jobs)))
        if stats is not None:stats.append((i,len(other),len(result)))
        if not result:return False
        if other:insert(other,result)
        for p in other:scores[p]=score(p)
    return True
