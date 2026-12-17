# explicit n where pure counting already forces more than k cuts over k letters
from math import comb
def irr(m): # permutations of m with no i,i+1 adjacent in order
    a=[1,1,1]
    for i in range(3,m+1): a.append((i-1)*a[i-1]+(i-2)*a[i-2])
    return a[m]
assert [irr(i) for i in (1,2,3,4)]==[1,1,3,11]
def tang(k,n): return sum(comb(k,j)*(k-2*j)**n for j in range(k+1))//2**k
for k in range(5,13):
    n=2
    while True:
        m=n//2
        if comb(2*m,m)//(m+1)*k**m*sum(comb(n-1,j)*irr(j+1) for j in range(k+1))<tang(k,n):break
        n+=2
    print("k",k,"counting forces >k cuts at length",n)
