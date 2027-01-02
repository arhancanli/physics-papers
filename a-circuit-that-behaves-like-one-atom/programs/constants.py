# Constants of Theorem 1 (one dressed pair), exact rationals, every quotient and root rounded outward; 3000 cells of density that cover [.35,.65]. Limit L -> infinity (rest O(L^-1/2)).
from fractions import Fraction as Q
from math import isqrt
def up(x,k=10**15): return Q(-((-x.numerator*k)//x.denominator),k)
def rt(x,k=10**24): return Q(isqrt((x.numerator*k)//x.denominator+1)+1,10**12)          # >= sqrt(x)
def run(M=10**4,g2=Q(25,9),t=Q(197803,10**10),Ds=Q(17),F2=Q(67765,10**5),cells=3000,hopscale=1):
    T=up(2*t*Q(M+1,2)**2); sN=rt(3*T/Ds); sY=rt(T*F2/(2*Ds)); be=Q(M+1,2*M)**2; dP=up(2*be*sN/M); worst=(Q(0),); m2=Q(1); cu=Q(0)
    for i in range(cells):
        lo=Q(35,100)+Q(3,10)*Q(i,cells); hi=lo+Q(3,10*cells)                                  # delta in [lo,hi]
        cmin=min(lo*(1-lo),hi*(1-hi)); cmax=Q(1,4) if lo<=Q(1,2)<=hi else max(lo*(1-lo),hi*(1-hi))
        u2=cmin**2-dP; U2=up((cmax+Q(2,M))**2+dP); a=M*max(abs(lo-Q(1,2)),abs(hi-Q(1,2)))+2   # u2 <= |B Psi|^2 <= U2, a >= |mean of S^z| + 1
        z=rt(a*a*U2+be**2*(2*a*sN+sN**2)); hop=up(24*hopscale*t*z*rt(U2)/u2); coul=g2/2*F2; cross=up(g2*dP*sY/u2); cost=hop+coul+cross; th=2*cost/Ds
        m2=min(m2,(1-th)*u2); cu=max(cu,cost)
        if th>worst[0]: worst=(th,hop,cross,coul,lo)
    return worst,m2,be,sN,sY,T,cu
w,m2,be,sN,sY,T,cu=run()
print('T<=%.2f std N<=%.3f std y<=%.3f | worst cell delta=%.4f: Coulomb %.4f hop<=%.4f cross<=%.4f, cost<=%.4f, theta<=%.4f | m_b^2>=%.5f so w>=%.5f, |W|<=%.6f, rho<=%.4f'%tuple(float(x) for x in (T,sN,sY,w[4],w[3],w[1],w[2],cu,w[0],Q(m2.numerator*10**5//m2.denominator,10**5),Q(m2.numerator*10**5//m2.denominator,10**5),be**2,be**2/m2)))
c=run(g2=12*Q(25,9),cells=300)[0][0]; d=run(Ds=Q(77,100),cells=300)[0][0]
print('CONTROLS that must give theta>1: charge squared times 12: %.2f; the full gap .77 in place of the sector gap 17: %.2f'%(float(c),float(d)))

import sys
ok=w[0]<=Q(2167,10000) and m2>=Q(4002,100000) and be**2/m2<=Q(157,100) and c>1 and d>1
print('ALL AS EXPECTED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
