from math import log
H=lambda p:0 if p<=0 or p>=1 else -p*log(p)-(1-p)*log(1-p)
def g(z,K): return H(z)+z*log(2)+H(min(z/2,.5))+z/2*log(2)-z/4*log(K)-(1-z)**2/3*log(2)
for e in range(8,60):
    m=max(g(i/20000,2.0**e) for i in range(20001))
    if m<0: print("K=2^%d works, max exponent %.4f"%(e,m));break
print([ (e,round(max(g(i/20000,2.0**e) for i in range(20001)),4)) for e in (20,24,28,30,32,36,40)])
