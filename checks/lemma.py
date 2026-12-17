# Random check of the edge inequality 2E <= 2N - Z + x + y, x+y <= Z/2 + 2q, on real shuffle squares built from cyclic-run factors
import random
from itertools import groupby
def solve(w,rng):
    n=len(w);S=[{(): None}]
    for i,c in enumerate(w):
        T={}
        for q in S[-1]:
            if len(q)+1<=n-i-1: T.setdefault(q+(c,),[]).append((q,0))
            if q and q[0]==c: T.setdefault(q[1:],[]).append((q,1))
        if not T or len(T)>4000: return None
        S.append(T)
    if () not in S[-1]: return None
    ops=[];q=()
    for i in range(n,0,-1):
        q,o=rng.choice(S[i][q]);ops.append(o)
    ops.reverse();fifo=[];pairs=[]
    for i,o in enumerate(ops):
        if o==0: fifo.append(i)
        else: pairs.append((fifo.pop(0),i))
    return pairs
rng=random.Random(1);ok=0;tight=0;hist={}
for _ in range(60000):
    q=rng.choice([0,0,1,2,3]);units=[];lets=[];junc=[]
    for b in range(q+1):
        s=rng.randrange(3)
        for t in range(rng.randint(1,9//(q+1)+1)): units.append(rng.randint(1,4));lets.append((s+t)%3)
    w=[];u=[]
    for a,(l,c) in enumerate(zip(units,lets)): w+= [c]*l;u+=[a]*l
    if any(w.count(c)%2 for c in range(3)) or len(w)>30: continue
    P=solve(w,rng)
    if P is None: continue
    ok+=1;E=sorted({(u[i],u[j]) for i,j in P});N=len(units)
    assert all(a[0]<=b[0] and a[1]<=b[1] for a,b in zip(E,E[1:]))
    L={i for i,_ in E};R={j for _,j in E};Z=2*N-len(L)-len(R)
    x=sum(a[0]==b[0] for a,b in zip(E,E[1:]));y=sum(a[1]==b[1] for a,b in zip(E,E[1:]))
    assert len(L|R)==N and 2*len(E)==2*N-Z+x+y and x+y<=Z/2+2*q and len(E)<=N-Z/4+q
    tight+=(len(E)==N-Z/4+q)
print("inequality held on",ok,"shuffle squares; tight in",tight)
