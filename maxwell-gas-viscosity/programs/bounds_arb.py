#!/usr/bin/env python3
"""Hard-sphere gas, viscosity (ELL=2) and heat conduction (ELL=1), program 2, built another way than program 1:
matrix elements from the splitting L = nu - K1 - K2 with Carleman's kernel k2(v,v') = 2 (2pi)^(-1/2) |v-v'|^(-1) exp(-(v'.y)^2/2), y=(v-v')/|v-v'|;
explicit function L g_k = A e + B g (the form is proved in the paper) recovered by linear algebra from exact moments (spare moments must fit);
residual norm by rigorous Arb quadrature on a contour that avoids 0; trial function = own Galerkin solution rounded to 160 decimals.
The bounds hold for ANY trial phi: 2<S,phi>-<phi,L phi> <= <S,L^-1 S> <= the same + |S - L phi|^2/gap.   usage: bounds_arb.py N ELL [damage]"""
import sys, resource
from flint import fmpq, fmpq_mat, fmpz, arb, acb, ctx
NT=int(sys.argv[1]); ELL=int(sys.argv[2]); DAMAGE=len(sys.argv)>3 and sys.argv[3]=="damage"
K0=2-ELL; N=NT+K0; W=15 if ELL==2 else 3; ctx.prec=900
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: sys.exit("STOP memory %.0f MB"%m)
    return m
from functools import lru_cache
@lru_cache(None)
def df(n):
    r=fmpz(1)
    while n>1: r*=n; n-=2
    return r
def binom(n,k):
    r=fmpz(1)
    for i in range(k): r=r*(n-i)//(i+1)
    return r
@lru_cache(None)
def fac(n):
    r=fmpz(1)
    for i in range(2,n+1): r*=i
    return r
def mul(p,q):
    r={}
    for k,c in p.items():
        for l,d in q.items():
            m=(k[0]+l[0],k[1]+l[1],k[2]+l[2]); x=c*d; r[m]=r[m]+x if m in r else x
    return r
def comb(*t):
    r={}
    for c,p in t:
        for k,x in p.items(): r[k]=r.get(k,fmpq(0))+c*x
    return r
def powers(p,n):
    L=[{(0,0,0):fmpq(1)}]
    for _ in range(n): L.append(mul(L[-1],p))
    return L
q=fmpq
# nu and K1: a=V^2, b=w^2/4, y=V.w ; v=V+w/2, v1=V-w/2 ; E |w| p in the unit 1/sqrt(pi)
X={(1,0,0):q(1),(0,1,0):q(1),(0,0,1):q(1)}; Y={(1,0,0):q(1),(0,1,0):q(1),(0,0,1):q(-1)}; xy={(1,0,0):q(1),(0,1,0):q(-1)}
@lru_cache(None)
def wE(a,b,i): h=i//2; return q(4)**h/(i+1)*q(df(2*(a+h)+1),fmpz(2)**(a+h))*4*fac(b+h+1)
@lru_cache(None)
def wK(P,z,r): return fac(P)*fmpz(2)**P*q(df(z-1),fmpz(2)**(z//2))*8*fac(r//2)
def Eabs(p):
    s=q(0)
    for (a,b,i),c in p.items():
        if i%2==0: s+=c*wE(a,b,i)
    return s
# K2: v = p+(z+r)y, v' = p+(z-r)y, P=p^2, r=|v-v'|/2 ; unit sqrt(pi)
VV={(1,0,0):q(1),(0,2,0):q(1),(0,1,1):q(2),(0,0,2):q(1)}; WW={(1,0,0):q(1),(0,2,0):q(1),(0,1,1):q(-2),(0,0,2):q(1)}; vw={(1,0,0):q(1),(0,2,0):q(1),(0,0,2):q(-1)}
def EK2(p):
    s=q(0)
    for (P,z,r),c in p.items():
        if z%2==0:
            assert r%2==0; s+=c*wK(P,z,r)
    return s
J=2*N+12
Xp=powers(X,J+N+2); Yp=powers(Y,N+1); Wp=powers(WW,N)
if ELL==2: hh1=comb((q(1,10),mul(xy,xy)),(q(-1,30),mul(X,Y))); hh2=comb((q(1,10),mul(vw,vw)),(q(-1,30),mul(VV,WW)))
else: hh1=comb((q(1,3),xy)); hh2=comb((q(1,3),vw))
def column(k):                                      # <g_j, L g_k> for all j, each step multiplies by v^2
    R1=mul(Yp[k],hh1); R2=mul(Wp[k],hh2); c=[]
    for j in range(J): c.append(XE[j+k+ELL]/W+Eabs(R1)-EK2(R2)); R1=mul(R1,X); R2=mul(R2,VV)
    return c
XE=[Eabs(p) for p in Xp]; cols=[column(k) for k in range(N)]; M=[[cols[k][j] for k in range(N)] for j in range(J)]; mem()
if DAMAGE: M[2][1]+=q(1,10**9)
asym=sum(M[j][k]!=M[k][j] for j in range(N) for k in range(N))
print("ELL=%d first matrix element/sqrt(pi) = %s, unsymmetric entries %d"%(ELL,M[K0][K0],asym),"" if ELL==2 else ", L v1 = 0: %s"%all(M[j][0]==0 for j in range(J)))
if asym: sys.exit("REFUSED: matrix not symmetric")
IO=[df(2*n+1)*sum(q((-1)**i*binom(n,i),fmpz(2)**i*(2*i+1)) for i in range(n+1)) for n in range(J+N+6)]   # int_R v^{2n+1} e g /sqrt(pi)
IE=[q(df(2*n-1),fmpz(2)**n) for n in range(J+N+6)]                                                         # int_R v^{2n} g^2 /sqrt(pi)
def explicit(k):
    ea=list(range(-2*ELL-1,2*k+4,2)); eb=list(range(-2*ELL,2*k+4,2)); D=len(ea)+len(eb)
    row=lambda j:[IO[(2*ELL+1+2*j+e)//2]/W for e in ea]+[IE[(2*ELL+2+2*j+e)//2]/W for e in eb]
    S=fmpq_mat(D,D,[x for j in range(D) for x in row(j)]);
    x=S.solve(fmpq_mat(D,1,[M[j][k] for j in range(D)])); x=[x[i,0] for i in range(D)]
    return dict(zip(ea,x)),dict(zip(eb,x[len(ea):])),J-D,sum(sum(a*b for a,b in zip(row(j),x))!=M[j][k] for j in range(D,J))
Fk=[explicit(k) for k in range(N)]; mem()
print("explicit functions: at least %d spare moments each, violated %d"%(min(f[2] for f in Fk),sum(f[3] for f in Fk)))
if any(f[3] for f in Fk) or min(f[2] for f in Fk)<3: sys.exit("REFUSED: explicit function does not fit")
E2=lambda n: q(df(2*n+1))                                  # E v^{2n}
src=lambda k: E2(k+2)/15 if ELL==2 else (E2(k+2)-5*E2(k+1))/6
T=range(K0,N); sol=fmpq_mat(NT,NT,[M[j][k] for j in T for k in T]).solve(fmpq_mat(NT,1,[src(k) for k in T]))
ten=fmpz(10)**160; xs=[q(0)]*N
for i,k in enumerate(T): z=sol[i,0]*ten; xs[k]=q(z.p//z.q,ten)
pi=arb.pi(); rp=pi.sqrt(); toarb=lambda z: arb(z.p)/arb(z.q)
quad=sum(xs[j]*M[j][k]*xs[k] for j in T for k in T); low=toarb(2*sum(xs[k]*src(k) for k in T)-quad)/rp
sL=sum(xs[k]*(M[0][k] if ELL==2 else (M[1][k]-5*M[0][k])/2) for k in T); S2=q(1) if ELL==2 else q(5,2)
sh=2*ELL+1; A={}; B={}
for k in T:
    for e,c in Fk[k][0].items(): A[e+sh]=A.get(e+sh,q(0))+c*xs[k]
    for e,c in Fk[k][1].items(): B[e+sh]=B.get(e+sh,q(0))+c*xs[k]
A={e:toarb(c) for e,c in A.items() if c}; B={e:toarb(c) for e,c in B.items() if c}; top=max(list(A)+list(B))
ca=[A.get(i,arb(0)) for i in range(top+1)]; cb=[B.get(i,arb(0)) for i in range(top+1)]
def horner(c,z):
    r=acb(0)
    for x in reversed(c): r=r*z+x
    return r
s2=arb(2).sqrt(); hp=(pi/2).sqrt()
def f(z,_):
    g=(-z*z/2).exp(); return (horner(ca,z)*((z/s2).erf()*hp)+horner(cb,z)*g)**2*g/z**(2*ELL)
R=34; ctx.prec=600; pts=[acb(-R),acb(-8),acb(-1),acb(0,1),acb(1),acb(8),acb(R)]; I=acb(0)
for a,b in zip(pts,pts[1:]): I+=acb.integral(f,a,b,rel_tol=arb(2)**-120,abs_tol=arb(2)**-120)
C=sum((abs(x)*hp for x in ca),arb(0))+sum((abs(x) for x in cb),arb(0)); d=top-ELL; assert R*R>=4*d
tail=2*C*C*arb(R)**(2*d)*(-arb(R*R)/2).exp()*2/R; val=I.real+arb(0,1)*tail
r2=toarb(S2-2*sL)+(2/pi).sqrt()/W*val; gap=pi/(8 if ELL==2 else 18)*(pi/2).sqrt(); up=low+r2/gap
print("N=%d |r|^2 = %s  tail < %s"%(NT,r2.str(8),tail.str(3)))
print("lower",low.str(20),"  upper",up.str(20),"  ratio to first approximation",(low*rp*(arb(16)/5 if ELL==2 else arb(64)/75)).str(12),"  peak MB %.0f"%mem())
