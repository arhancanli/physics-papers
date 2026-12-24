# The numbers of Section 6 in exact fractions, all roundings upward; T=gamma^2/N_t>=24 and every even N_t>=4 (the worst case is N_t=4). Control: T=20 must fail.
from fractions import Fraction as F
import math, sys
def check(T,a=F(2,5),ea=F(14919,10000)):                          # ea > e^(2/5)
    N=4; k=F(1,T*N); root=F(math.isqrt(k.numerator*10**24//k.denominator)+1,10**12)     # >= sqrt(k)
    s=N*(F(4,3)*k+F(4,3)*k**2+F(16,9)*k**3+2*k*root); v=s/(1-s/2)                       # e^s-1 <= s/(1-s/2)
    y=F(5,12)*ea*(1+v)**2
    for i in range(1,400):
        f=F(i,100)
        if y*(1+v*f)**5<=f:
            t=(1+v)*y*((1+v*f)**6-1); return float(s),float(v),float(y),float(f),float(t),t<a
    return float(s),float(v),float(y),None,None,False
partial=sum(F(2,5)**k/math.factorial(k) for k in range(12)); assert partial+F(1,10**9)<F(14919,10000)
a,b=check(24),check(20)
for T,r in ((24,a),(20,b)): print('T >=',T,'exponent %.6f v %.6f y %.6f f %s sum %s below 2/5: %s'%(r[0],r[1],r[2],r[3],r[4] and round(r[4],6),r[5]))
ok=a[5] and not b[5]; print('RESULT polymer sum','PASS (control T=20 fails, as it must)' if ok else 'FAIL'); sys.exit(int(not ok))
