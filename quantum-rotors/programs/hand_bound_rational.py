# Closed-form bound, 2 of 2 (exact fractions, own formulas and code): same positivity, every transcendental replaced by a rational one-sided bound. Not needed for the theorems.
from fractions import Fraction as F
from math import isqrt
def bes(n,k,terms=80):
    x=F(k)/2; f=F(1)
    for j in range(1,n+1): f*=x/j
    lo=F(0)
    for m in range(terms): lo+=f; f*=x*x/((m+1)*(m+1+n))
    return lo, lo+2*f                       # remaining terms decrease by more than 1/2 each
def exp_up(x,N=40):                          # x>=0 rational, small: Taylor + geometric tail
    s=F(0);t=F(1)
    for j in range(N): s+=t; t=t*x/(j+1)
    assert x<F(N,2); return s+2*t
def rt_up(a):                                # sqrt upper bound to 1e-12
    M=10**24; return F(isqrt(int(a*M))+1,10**12)
EU=exp_up(F(69,100))
def el(x,N=40):
    s=F(0);t=F(1)
    for j in range(N): s+=t; t=t*x/(j+1)
    return s
EL=el(F(69,100))                              # EL < e^{0.69} < EU ;  e^{-s n^2/2}=e^{-0.69 n^2}, s=1.38
def up_low(kind,n,k1,k2,u):
    if kind=='direct':
        k=k1; r=1; E=2*u*(n*n*(4*k2+F(8,3)*k1)+F(1,3)*k1*rt_up(k1*k1+n*n)); E0=2*u*k1*k1/3
    else:
        k=k2; r=2; E=2*u*(F(16,3)*k2*n*n+F(2,3)*k2*rt_up(k2*k2+n*n)); E0=F(4,3)*u*k2*k2
    a,b=bes(0,k),bes(n,k)
    return EU**(-n*n)*(a[0]/b[1])**r/exp_up(E0), EL**(-n*n)*(a[1]/b[0])**r*exp_up(E)
def verdict(k1,k2,u):
    res=[]
    for kind in('direct','diagonal'):
        T={n:up_low(kind,n,k1,k2,u) for n in range(1,8)}
        # tail n>=8 : consecutive ratio of upper bounds <= 1/2 is checked for 7->8 and the ratio only falls (I_n log-concave, 2^{-2n-1} wins)
        u8=up_low(kind,8,k1,k2,u)[1]; assert u8<T[7][1]/2
        low=1-2*T[1][1]+2*T[2][0]-2*sum(T[n][1] for n in range(3,8))-4*u8
        mono=2*T[1][0]-8*T[2][1]-6*T[3][1]
        res.append((kind,float(low),float(mono),low>0 and mono>0))
    return res
for a in ((4,8,F(1,5000)),(4,8,F(1,4000)),(4,8,F(1,500)),(2,8,F(1,5000))):
    print("RESULT",a[0],a[1],a[2],verdict(F(a[0]),F(a[1]),a[2]))
