# same check for reverse shuffle squares: U and V^R are shuffles of the same pair (A,B)
import random
from functools import lru_cache
rng=random.Random(5);ok=0
def solve(U,V):
    n=len(U)
    # process U left to right and V^R left to right via state = (i, word pending for A, word pending for B) built by choosing split of U then matching V^R
    for _ in range(40):
        lab=[rng.randrange(2) for _ in U]
        A=[i for i in range(n) if lab[i]==0];B=[i for i in range(n) if lab[i]==1]
        R=list(range(n-1,-1,-1));S={(0,0):None};hist=[S]
        for t in range(n):
            T={}
            for (a,b) in hist[-1]:
                if a<len(A) and U[A[a]]==V[R[t]]:T.setdefault((a+1,b),(a,b))
                if b<len(B) and U[B[b]]==V[R[t]]:T.setdefault((a,b+1),(a,b))
            if not T:break
            hist.append(T)
        else:
            s=(len(A),len(B));pa=[];pb=[]
            for t in range(n,0,-1):
                p=hist[t][s]
                (pa if p[0]<s[0] else pb).append((A[p[0]] if p[0]<s[0] else B[p[1]],R[t-1]));s=p
            return pa,pb
for _ in range(300000):
    q=rng.choice([0,1,2,3]);units=[];lets=[];fac=[]
    for b in range(q+1):
        s=rng.randrange(3)
        for t in range(rng.randint(1,10//(q+1)+1)):units.append(rng.randint(1,3));lets.append((s+t)%3);fac.append(b)
    w=[];u=[]
    for a,(l,c) in enumerate(zip(units,lets)):w+=[c]*l;u+=[a]*l
    if len(w)%2:continue
    h=len(w)//2
    if sorted(w[:h])!=sorted(w[h:]):continue
    r=solve(w[:h],w[h:])
    if r is None:continue
    # units split at the midpoint (one extra cut)
    key=[(x,i>=h) for i,x in enumerate(u)];ids={k:i for i,k in enumerate(dict.fromkeys(key))};un=[ids[k] for k in key];N=len(ids);J=q+1
    E=0;mem=[set(),set()]
    for c,P in enumerate(r):
        ed={(un[i],un[h+j]) for i,j in P};E+=len(ed)
        for a,b in ed:mem[c]|={a,b}
    Z=len(mem[0]^mem[1]);assert len(mem[0]|mem[1])==N
    assert E<=N-Z/4+J,(E,N,Z,J)
    ok+=1
print("reverse inequality held on",ok,"examples")
