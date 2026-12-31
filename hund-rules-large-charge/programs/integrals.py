# exact hydrogenic integrals inside one shell and with full shells: unnormalised orbitals with rational coefficients, everything a Fraction
from fractions import Fraction as F
from math import factorial as f
from functools import lru_cache
from itertools import product
# radial functions: polynomial in r (dict power->coef) times exp(-r/n), nuclear charge 1
def radial(n,l):
    # r^l L_{n-l-1}^{2l+1}(2r/n)
    N=n-l-1; a=2*l+1; d={}
    for i in range(N+1):
        c=F((-1)**i*f(N+a),f(N-i)*f(a+i)*f(i))*F(2,n)**i
        d[l+i]=c
    return d
def pm(p,q):
    d={}
    for a,x in p.items():
        for b,y in q.items(): d[a+b]=d.get(a+b,0)+x*y
    return d
@lru_cache(None)
def Rk(k,na,la,nc,lc,nb,lb,nd,ld):   # density (a,c) at r, (b,d) at r'
    P=pm(radial(na,la),radial(nc,lc)); Q=pm(radial(nb,lb),radial(nd,ld)); al=F(1,na)+F(1,nc); be=F(1,nb)+F(1,nd); T=F(0)
    for p,x in P.items():
        for q,y in Q.items():
            s=F(0); m=q+2+k; e=p+1-k
            c=F(f(m))/be**(m+1); s+=c*(F(f(e))/al**(e+1)-sum(be**j/f(j)*f(e+j)/(al+be)**(e+j+1) for j in range(m+1)))
            m=q+1-k; e=p+2+k
            c=F(f(m))/be**(m+1); s+=c*sum(be**j/f(j)*f(e+j)/(al+be)**(e+j+1) for j in range(m+1))
            T+=x*y*s
    return T
@lru_cache(None)
def radnorm(n,l):
    P=pm(radial(n,l),radial(n,l)); return sum(x*F(f(p+2))/F(2,n)**(p+3) for p,x in P.items())
# angular functions as polynomials in u=x+iy, v=x-iy, z: dict (i,j,k)->coef ; u*v=x^2+y^2
ANG={(0,0):{(0,0,0):F(1)},(1,1):{(1,0,0):F(1)},(1,0):{(0,0,1):F(1)},(1,-1):{(0,1,0):F(1)},
     (2,2):{(2,0,0):F(1)},(2,1):{(1,0,1):F(1)},(2,0):{(0,0,2):F(2),(1,1,0):F(-1)},(2,-1):{(0,1,1):F(1)},(2,-2):{(0,2,0):F(1)}}
def conj(p): return {(j,i,k):c for (i,j,k),c in p.items()}
def mul(p,q):
    d={}
    for a,x in p.items():
        for b,y in q.items():
            t=(a[0]+b[0],a[1]+b[1],a[2]+b[2]); d[t]=d.get(t,0)+x*y
    return d
def av(p):   # sphere average; <(x^2+y^2)^i z^(2m)> = int_0^1 (1-t^2)^i t^(2m) dt
    s=F(0)
    for (i,j,k),c in p.items():
        if i==j and k%2==0:
            s+=c*sum(F((-1)**h*f(i),f(h)*f(i-h)*(k+2*h+1)) for h in range(i+1))
    return s
@lru_cache(None)
def angnorm(l,m): return av(mul(conj(ANG[l,m]),ANG[l,m]))
def legendre(k): return {k-2*h:F((-1)**h*f(2*k-2*h),2**k*f(h)*f(k-h)*f(k-2*h)) for h in range(k//2+1)}
@lru_cache(None)
def Ak(k,a,b,c,d):  # << conj(a)c(1) P_k(1.2) conj(b)d(2) >>, a=(l,m)
    p=mul(conj(ANG[a]),ANG[c]); q=mul(conj(ANG[b]),ANG[d]); s=F(0)
    for e,x in legendre(k).items():
        # (n1.n2)^e = ((u1 v2+v1 u2)/2 + z1 z2)^e
        for i in range(e+1):
            for j in range(e+1-i):
                h=e-i-j; w=x*F(f(e),f(i)*f(j)*f(h))*F(1,2**(i+j))
                A=av(mul(p,{(i,j,h):F(1)}))
                if A: s+=w*A*av(mul(q,{(j,i,h):F(1)}))
    return s
def V(n1,a,n2,b,n3,c,n4,d):  # <ab|1/r12|cd>, unnormalised
    if a[1]+b[1]!=c[1]+d[1]: return F(0)
    s=F(0)
    for k in range(abs(a[0]-c[0]),a[0]+c[0]+1,2):
        if k<abs(b[0]-d[0]) or k>b[0]+d[0] or (k+b[0]+d[0])%2: continue
        A=Ak(k,a,b,c,d)
        if A: s+=A*Rk(k,n1,a[0],n3,c[0],n2,b[0],n4,d[0])
    return s
def nrm(n,a): return radnorm(n,a[0])*angnorm(*a)
def corepot(n,l):  # first-order energy of one 3l electron in the field of all full shells below n (exact)
    a=(l,0); s=F(0)
    for n2 in range(1,n):
        for l2 in range(n2):
            for m in range(-l2,l2+1):
                b=(l2,m); s+=(2*V(n,a,n2,b,n,a,n2,b)-V(n,a,n2,b,n2,b,n,a))/(nrm(n,a)*nrm(n2,b))
    return s
def coreE(n):
    s=F(0); O=[(q,(l,m)) for q in range(1,n) for l in range(q) for m in range(-l,l+1)]
    for x,a in O:
        for y,b in O: s+=(2*V(x,a,y,b,x,a,y,b)-V(x,a,y,b,y,b,x,a))/(nrm(x,a)*nrm(y,b))
    return s
