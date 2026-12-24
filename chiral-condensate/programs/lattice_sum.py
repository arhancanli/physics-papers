# Rigorous upper bound of J_d = int |C|/(1-|C|) d^dp/(2 pi)^d, C=(1/d) sum cos p_i (Lemma 4.2). usage: python3 lattice_sum.py d K
# J = [W-1] + int |C|/(1-C^2), W=int 1/(1-C).  With an even polynomial P(C^2)>=|C| on [-1,1]: |C|/(1-C^2) <= P(t)/(1-t), t=C^2; P(t)=P(1)-(1-t)Q(t) => <= P(1) W - E Q(C^2).
import sys
from fractions import Fraction as F
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog
from flint import arb, acb, ctx
ctx.prec=120
d=int(sys.argv[1]); K=int(sys.argv[2])
# exact moments E C^{2k} = (number of closed 2k-step walks)/(2d)^{2k}
def conv(a,b,n): return [sum(comb(2*k,2*j)*a[j]*b[k-j] for j in range(k+1)) for k in range(n+1)]
one=[comb(2*k,k) for k in range(K+1)]; w=[1]+[0]*K
for _ in range(d): w=conv(w,one,K)
mom=[F(w[k],(2*d)**(2*k)) for k in range(K+1)]; print("E C^2, C^4, C^6:",[str(x) for x in mom[1:4]])
# Watson: W = int_0^oo (e^{-t/d} I_0(t/d))^d dt = d int_0^oo (e^{-s}I_0(s))^d ds ; tail: e^{-s}I_0(s) <= (2 pi s)^{-1/2}(1+1/(4s)) for s>=20 (Lemma 4.2)
S=arb(3000)
def g(z,_): return ((-z).exp()*z.bessel_i(0))**d
W=arb(0); pts=[0,1,4,16,64,256,1024,3000]
for a,b in zip(pts,pts[1:]): W+=acb.integral(g,a,b,abs_tol=1e-15,rel_tol=1e-15).real
tail=(1/(2*arb.pi()))**(arb(d)/2)*(1+1/(4*S))**d*S**(1-arb(d)/2)/(arb(d)/2-1)
Wu=d*(W+tail); print("W between",(d*W).str(12),"and",Wu.str(12))
Wmax=F(int(float(Wu.upper())*10**12)+3,10**12); assert arb(Wmax.numerator)/Wmax.denominator>Wu
# LP for P(t)=sum p_k t^k, k=0..K : minimise P(1)Wmax - sum_k p_k * E[(1-t^k)/(1-t)]
t=np.r_[np.linspace(0,1,1500)**2]; m=[float(x) for x in mom]; cost=[float(Wmax)-sum(m[:k]) for k in range(K+1)]
# Chebyshev basis for stability
Tb=np.polynomial.chebyshev.chebvander(2*t-1,K); cv=np.array([np.r_[np.polynomial.chebyshev.cheb2poly(np.eye(K+1)[k])] if k>0 else np.array([1.]) for k in range(K+1)],dtype=object)
def poly(k): # T_k(2t-1) exact in t
    a=[F(1)];b=[F(-1),F(2)]
    if k==0: return a
    for _ in range(k-1):
        c=[F(0)]*(len(b)+1)
        for i,x in enumerate(b): c[i]-=2*x; c[i+1]+=4*x
        for i,x in enumerate(a): c[i]-=x
        a,b=b,c
    return b
B=[poly(k) for k in range(K+1)]
cst=[float(sum(x*(Wmax-sum(mom[:i])) for i,x in enumerate(b))) for b in B]
r=linprog(cst,A_ub=-Tb,b_ub=-np.sqrt(t)-2e-5,bounds=[(None,None)]*(K+1))
q=[F(int(round(v*10**9)),10**9) for v in r.x]; p=[F(0)]*(K+1)
for v,b in zip(q,B):
    for i,x in enumerate(b): p[i]+=v*x
# verify P(x^2)-x>=0 on [0,1] with arb, bisection, centred form
def ev(c,x):
    s=arb(0)
    for a in reversed(c): s=s*x+arb(a.numerator)/a.denominator
    return s
R=[F(0)]*(2*K+1)
for i,x in enumerate(p): R[2*i]=x
R[1]-=1
def tay(x0): # exact Taylor coefficients at a rational point, enclosed
    c=[arb(a.numerator)/a.denominator for a in R]; n=len(c)
    for i in range(n):
        for j in range(n-2,i-1,-1): c[j]+=c[j+1]*x0
    return c
def pos(a,b,dep=0):
    x0=arb((a+b)/2); h=arb((b-a)/2).upper(); c=tay(x0); s=c[0]-c[1].abs_upper()*h-c[2].abs_upper()*h**2; hh=h**3
    for y in c[3:]: s-=y.abs_upper()*hh; hh*=h
    if s>0: return 1
    if dep>40: raise SystemExit("majorant fails near %r"%((a+b)/2))
    return pos(a,(a+b)/2,dep+1)+pos((a+b)/2,b,dep+1)
ctx.prec=300; n=sum(pos(i/16,(i+1)/16) for i in range(16)); print("majorant verified on",n,"intervals")
J=sum(p)*Wmax-sum(p[k]*sum(mom[:k]) for k in range(K+1))+(Wmax-1)
print("RESULT J_%d <= %.7f ; with d=4: (3/8)J=%.7f"%(d,float(J)+1e-12,3*float(J)/(2*d)))
