# Fourth set: own numbers for a_*(d,Dl), own certificate Y_3(0.11), Theorem 4 conditions. Written separately.
import numpy as np, math, resource
from fractions import Fraction as Fr
def dos(d,n):   # values of l=2d-2sum cos p on a midpoint mesh, momenta by symmetry in (0,pi)
    p=(np.arange(n)+.5)*math.pi/n; c=2*np.cos(p)
    if d==2: h=(c[:,None]+c[None,:]).ravel()
    else: h=(c[:,None,None]+c[None,:,None]+c[None,None,:]).ravel()
    return h
def F(d,h): return 2*d/(4*d*d-h*h)
def Y(d,q,h): return np.sqrt(np.maximum(F(d,h)-2*q+2*d*q*q,0)).mean()
def rich(d,q,n):  # mesh error is O(n^-(d-1)): Richardson
    a,b=Y(d,q,H[d][0]),Y(d,q,H[d][1]); k=2**(d-1); return (k*b-a)/(k-1)
H={2:(dos(2,400),dos(2,800)),3:(dos(3,64),dos(3,128))}
print("Watson check", (4*F(3,H[3][1]).mean()-0)/4 , "(0.252731, mesh)")
def astar(d,Dl):
    best=max(((.5-d*q-(1+Dl)*rich(d,q,0)**2/(8*q)),q) for q in np.arange(.05,.24,.0025)); return best
for d in (3,2):
    print("d=%d"%d," ".join("%.4f:%.4f(q=%.3f)"%((Dl,)+astar(d,Dl)) for Dl in (0,.018,1/9,.139,.232,.25,.568,.977148,1)))
# certificate: Y=mean y^{-1/2}(1/6-c y)^{1/2}, y=1-(h/6)^2, c=2q-6q^2; expand in y: all terms k>=1 negative, truncation gives an upper bound
q=Fr(11,100); c=2*q-6*q*q; x=6*c; assert 0<x<1
N=400
# return probabilities p_{2n}=6^{-2n} C(2n,n) sum_k C(n,k)^2 C(2k,k)
P=[]
for n in range(N+1):
    s=sum(math.comb(n,k)**2*math.comb(2*k,k) for k in range(n+1)); P.append(Fr(math.comb(2*n,n)*s,36**n))
P=[float(z) for z in P]   # correctly rounded: error 1e-16 each
tot=6*0.2527310098587   # 6*Watson = sum p_{2n}
tail=tot-sum(P); assert tail>0
def ser(al):  # coefficients of (1-v)^al
    a=[1.0]
    for n in range(1,N+2): a.append(a[-1]*(n-1-al)/n)
    return a
def mean_pow(al,up):
    a=ser(al); s=sum(a[n]*P[n] for n in range(N+1))
    # beyond N the coefficients have one sign and decrease in modulus
    t=a[N+1]*tail
    return s+(t if (t>0)==up else 0)
bk=1.0; S=mean_pow(-.5,True)
for k in range(1,25):
    bk*=(.5-k+1)/k*(-1)      # (-1)^k binom(1/2,k) <0
    assert bk<0
    S+=bk*float(x)**k*mean_pow(k-.5,False)
Yub=S/math.sqrt(6)
print("own series bound Y_3(0.11) <= %.6f (claim 0.251994; mesh %.6f)"%(Yub,rich(3,.11,0)))
print("a_*(3,Dl) >= 1/2-0.33-2Y^2/0.88 = %.5f for every Dl<=1"%(.17-2*Yub**2/.88))
# theorem 4
def aB(d,t,J,U,V):
    u=1-1/(1+128*d*t*t/U**2)
    return max((1-u)*(.5-d*q)-q*(2*d*V/J+16*d*t*t/(U*J))-rich(d,q,0)**2/(8*q) for q in np.arange(.05,1/(2*d)+1e-9,.0025))
print("Thm4 d=2:",[round(aB(2,*z),4) for z in((0,1,1e9,0),(.1,1,20,0),(1,1,1000,0),(1,1,2000,.002))],"d=3 t=V=0:",round(aB(3,0,1,1e9,0),4))
for d in (3,2):
    lo,hi=0,.1
    for _ in range(30):
        m=(lo+hi)/2
        if aB(d,1,1,1/m,0)>0: lo=m
        else: hi=m
    print("d=%d threshold t^2/(UJ) at t=J: %.4f"%(d,lo))
# how the constant falls with eta_l: a(eta)=max (1-eta)(1/2-3q)-(1+Dl)Y^2/(8q)
for Dl in (0,1/9,.977148):
    f=lambda e:max((1-e)*(.5-3*q)-(1+Dl)*rich(3,q,0)**2/(8*q) for q in np.arange(.05,.15,.0025))
    lo,hi=0,.9
    for _ in range(30):
        m=(lo+hi)/2
        if f(m)>f(0)/2: lo=m
        else: hi=m
    print("Dl=%.3f: half of the constant is kept for eta_l <= %.4f"%(Dl,lo))
print("RESULT ok MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
