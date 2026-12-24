# Lemma 4.2, second part: upper bound of J^(N) = (1/N) sum_{p0} int d^3p/(2pi)^3 |C|/(1-|C|), C=(cos p0+..+cos p3)/4, valid for ALL even N >= N0. usage: python3 lattice_sum_time.py N0 K
# |C|/(1-C^2) <= sum_{k<K} S_k C^{2k} + S_K C^{2K}/(1-C^2) with S_K>=0; for S_k<0 the smaller moment of N=oo is used; moments and W^(N) are non-increasing in N
import sys, numpy as np
from fractions import Fraction as F
from math import comb
from scipy.optimize import linprog
from flint import arb, acb, ctx
NT=int(sys.argv[1]); K=int(sys.argv[2]); ctx.prec=120
def conv(a,b): return [sum(comb(2*k,2*j)*a[j]*b[k-j] for j in range(k+1)) for k in range(K+1)]
one=[comb(2*k,k) for k in range(K+1)]; w=[sum(comb(2*k,k+n*NT//2) for n in range(-(2*K)//NT-1,(2*K)//NT+2) if 0<=k+n*NT//2<=2*k) for k in range(K+1)]
for _ in range(3): w=conv(w,one)
m=[F(w[k],8**(2*k)) for k in range(K+1)]
wi=one
for _ in range(3): wi=conv(wi,one)
mi=[F(wi[k],8**(2*k)) for k in range(K+1)]; assert all(a<=b for a,b in zip(mi,m))
S=4000
def g(z,_):
    t=acb(0)
    for n in range(NT): t+=(z*((2*arb.pi()*n/NT).cos()-1)).exp()
    return t/NT*((-z).exp()*z.bessel_i(0))**3
W=arb(0); pts=[0,1,4,16,64,256,1024,S]
for a,b in zip(pts,pts[1:]): W+=acb.integral(g,a,b,rel_tol=1e-14,abs_tol=1e-14).real
gap=1-(2*arb.pi()/NT).cos(); tail=(arb(1)/NT+(-gap*S).exp())*(1/(2*arb.pi())).sqrt()**3*(1+arb(1)/(4*S))**3*2/arb(S).sqrt()
Wu=4*(W+tail); Wm=F(int(float(Wu.upper())*10**12)+3,10**12); assert arb(Wm.numerator)/Wm.denominator>Wu
x=np.r_[np.linspace(0,1,1201)]; t=x*x; A=np.stack([t**k*(1-t) for k in range(K)]+[t**K],1) # times (1-t): need >= x
c=np.array([float(m[k]) for k in range(K)]+[float(Wm-sum(m[:K]))])
r=linprog(np.r_[c,-np.array([float(v) for v in mi[:K]])],A_ub=np.hstack([-A,A[:,:K]]),b_ub=-x-3e-5,bounds=[(0,60)]*(2*K+1)); q=[F(int(round(v*10**9)),10**9) for v in np.r_[r.x[:K]-r.x[K+1:],r.x[K]+1e-8]]
R=[F(0)]*(2*K+3) # sum S_k (x^{2k}-x^{2k+2}) + S_K x^{2K} - x
for k in range(K): R[2*k]+=q[k]; R[2*k+2]-=q[k]
R[2*K]+=q[K]; R[1]-=1
def tay(x0):
    c=[arb(a.numerator)/a.denominator for a in R]; n=len(c)
    for i in range(n):
        for j in range(n-2,i-1,-1): c[j]+=c[j+1]*x0
    return c
def pos(a,b,dep=0):
    x0=arb((a+b)/2); h=arb((b-a)/2).upper(); c=tay(x0); s=c[0]; hh=h
    for y in c[1:]: s-=y.abs_upper()*hh; hh*=h
    if s>0: return 1
    if dep>40: raise SystemExit("majorant fails")
    return pos(a,(a+b)/2,dep+1)+pos((a+b)/2,b,dep+1)
ctx.prec=300; n=sum(pos(i/16,(i+1)/16) for i in range(16))
assert q[K]>=0; J=sum(q[k]*(m[k] if q[k]>=0 else mi[k]) for k in range(K))+q[K]*(Wm-sum(m[:K]))+Wm-1
print("W^(%d) <= %.8f, majorant checked on %d intervals"%(NT,float(Wm),n)); print("RESULT J^(Nt) <= %.6f for every even Nt >= %d ; (3/8)J = %.6f"%(float(J)+1e-9,NT,3/8*float(J)))
