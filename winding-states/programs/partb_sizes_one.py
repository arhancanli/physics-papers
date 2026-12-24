# Set one. How large are n and L in the theorem on equal sides? h = s^2/20 (the largest value allowed), gamma = 3/10. x = ln n; every condition of the proof in logarithms.
import sys
from math import *
I={2:.642882,3:.455344}; gamma=.3
def conditions(d,U,k,x):
    r=U/2; s=1-I[d]*sqrt(r); h=s*s/20; g=h**4/8; B=4*pi*(s-6*h)*(1 if d==2 else h); lnL=x/gamma; lnb=lnL-x
    M0=(4/(g*h*h)+32/h**2)*4*pi*(s-6*h)*x                                    # number of bad squares
    c={}
    c['discs']=(s-4*h)*(x+log(h/3)-log(M0))>=(s-6*h)*x
    c['b']=lnb>=log(max(3,1/h)) and (2*d-3)*lnb>=log(27*pi**2/4*U/h**5)      # label pays its gradient
    eps=log(sqrt(2*r)*d)+d*x-lnb; second=log(8*h**3)+d*x+(d-2)*lnb-2*exp(min(lnb/2,700))
    c['eps']=max(eps,second)+log(2)-(d-2)*lnL<=log(min(h*h,h*(1-5*h)*B*x/2))
    if k:
        c['twist']=x>=12996*k*k/B
        c['window']=2*pi**2*k*k*1.001<=(1-4*h)*(1-3*h)*B*x/32
        c['eps cut']=max(eps,second)+log(2)-(d-2)*lnL<=log(h*(1-3*h)*B*x/32)
    return c
def smallest(d,U,k):
    lo,hi=1.,1e9
    for _ in range(200):
        m=sqrt(lo*hi)
        if all(conditions(d,U,k,m).values()): hi=m
        else: lo=m
    return hi
for d in (2,3):
    for U in (.1,1.):
        a,b=smallest(d,U,0),smallest(d,U,1); need=[z for z,v in conditions(d,U,1,b*.999).items() if not v]
        print('SIZE %d %g | (0),(a): ln n >= %d, L >= 10^%d | (b), k=1: ln n >= %d, L >= 10^%d | last condition: %s'%(d,U,ceil(a),ceil(a/gamma/log(10)),ceil(b),ceil(b/gamma/log(10)),need))
# a = 0 everywhere: Y = g a1^4 n^2 against 4 pi (s-6h) ln n
for U in (.1,1.):
    s=1-I[2]*sqrt(U/2); h=s*s/20; g=h**4/8; n=2
    while g*(s-2*h)**2*n*n<4*pi*(s-6*h)*log(n): n=int(n*1.001)+1
    print('ZERO d=2 U/J=%g: with a=0 everywhere the lemma on sectors is false up to n=%.2g'%(U,n))
print('RESULT PASS')
