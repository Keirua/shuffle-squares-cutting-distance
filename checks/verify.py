# Independent check: tuple-based "lead" DP on strings, no shared code with the C search.
import sys, itertools
from functools import lru_cache
def shuffle_square(w):
    n=len(w)
    S={""}
    for i,ch in enumerate(w):
        T=set()
        for q in S:
            if q and q[0]==ch: T.add(q[1:])
            if len(q)+1<=n-i-1: T.add(q+ch)
        S=T
        if not S: return False
    return "" in S
def brute(w):  # definitional: choose positions of first copy
    n=len(w)
    for c in itertools.combinations(range(1,n),n//2-1):
        c=(0,)+c; s=set(c)
        if "".join(w[i] for i in c)=="".join(w[i] for i in range(n) if i not in s): return True
    return False
if __name__=="__main__":
    import random
    for _ in range(3000):
        n=random.choice([2,4,6,8,10,12]); w="".join(random.choice("012") for _ in range(n))
        assert brute(w)==shuffle_square(w)
    print("DP agrees with definition on 3000 random words")
    for w in sys.argv[1:]:
        n=len(w); print(w,n,{c:w.count(c) for c in "012"})
        seen=set(); 
        for i in range(0,n+1):
            for j in range(i,n+1):
                for k in range(j,n+1):
                    P=(w[:i],w[i:j],w[j:k],w[k:])
                    for p in itertools.permutations(P): seen.add("".join(p))
        bad=[x for x in seen if shuffle_square(x)]
        print("  distinct rearrangements with <=4 factors:",len(seen)," shuffle squares among them:",len(bad))
