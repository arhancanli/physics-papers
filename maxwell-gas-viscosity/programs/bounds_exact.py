#!/usr/bin/env python3
"""Hard-sphere gas, viscosity (ELL=2) and heat conduction (ELL=1): exact two-sided bounds, rational arithmetic (program 1).
usage: bounds_exact.py N ELL [damage].  ELL=1: H = v1, source B = v1 (v^2-5)/2, kappa = <B, L^{-1} B>, gap = (pi/18) sqrt(pi/2) on the complement of v1.
Linearised operator (kernel ((v-v1).w)_+, diameter 1, unit Gaussian M), on g = p(v^2) H(v), H = v1 v2:
  (Lg)(v) = pi E_{v1} |w| [ g(v) + g(v1) - 2 avg_s g(V + |w| s/2) ],  V=(v+v1)/2, w=v-v1.
c = <H, L^{-1} H>.  Lower bound c_N (Galerkin), upper bound c_N + |H - L phi_N|^2 / gap, gap = (pi/8) sqrt(pi/2).
Matrix computed twice (pair form / explicit function). |L phi|^2 exact in Q pi + Q sqrt3."""
import sys, resource
from fractions import Fraction as F
from math import comb, factorial, pi, sqrt
NT=int(sys.argv[1]); ELL=int(sys.argv[2]); DAMAGE=len(sys.argv)>3 and sys.argv[3]=="damage"
K0=2-ELL; N=NT+K0; W={1:3,2:15}[ELL]                # trial functions g_k, k=K0..N-1
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: sys.exit("STOP memory %.0f MB"%m)
    return m
def add(p,q,s=1):
    r=dict(p)
    for k,c in q.items():
        r[k]=r.get(k,0)+s*c
        if r[k]==0: del r[k]
    return r
def mul(p,q):
    r={}
    for k,c in p.items():
        for l,d in q.items():
            m=tuple(a+b for a,b in zip(k,l)); r[m]=r.get(m,0)+c*d
    return {k:c for k,c in r.items() if c}
def pw(p,n,one):
    r=one
    for _ in range(n): r=mul(r,p)
    return r
# q_k(A,B): avg over s of g_k(V + rho s) = H(V) q_k(A,B), A=V^2, B=rho^2
def qk(k):
    r={}
    for i in range(k+1):
        base=pw({(1,0):F(1),(0,1):F(1)},k-i,{(0,0):F(1)}); c=F(comb(k,i)*2**i)
        if ELL==1:
            h=(i+1)//2; t={(h,h):c/(i+1)} if i%2==0 else {(h-1,h):c/(i+2)}
        elif i%2==0:
            h=i//2                       # y^i=(AB)^h t^i ; times (2A - B + 3B t^2)/(2A)
            t={}
            t=add(t,{(h,h):c/(i+1)})
            z=-F(1,2)/(i+1)+F(3,2)/(i+3)
            if z: t=add(t,{(h-1,h+1):c*z})
        else:
            h=(i+1)//2
            t={(h-1,h):c*2/(i+2)}
        r=add(r,mul(base,t))
    assert all(a>=0 for a,b in r)
    return r
Q=[qk(k) for k in range(N)]
# ---- pair form: L_jk = (pi/2) E |w| (G_j G_k - Gbar_j Gbar_k) = sqrt(pi) * rational
def EV(a): # E V^{2a}, V ~ N(0,1/2)
    r=F(1)
    for i in range(a): r*=F(2*i+3,2)
    return r
def Ew(b): return 4*factorial(b+1)     # E |w| rho^{2b} * sqrt(pi)
def ev(p): return sum(c*EV(a)*Ew(b) for (a,b),c in p.items())
def tavg(p): # monomials A^a B^b y^i, y=rho V t
    r={}
    for (a,b,i),c in p.items():
        if i%2==0: r=add(r,{(a+i//2,b+i//2):c/(i+1)})
    return r
S={(1,0,0):F(1),(0,1,0):F(1),(0,0,1):F(2)}; T={(1,0,0):F(1),(0,1,0):F(1),(0,0,1):F(-2)}; one={(0,0,0):F(1)}
Sp=[pw(S,n,one) for n in range(2*N+2)]; Tp=[pw(T,n,one) for n in range(N+2)]
dot2=pw({(1,0,0):F(1),(0,1,0):F(-1)},2,one)
P2=add({k:F(3)*c for k,c in dot2.items()},mul(S,T),-1)   # 3 (v.v1)^2 - v^2 v1^2
L=[[None]*N for _ in range(N)]; X0=[[None]*N for _ in range(N)]
for j in range(N):
    for k in range(j,N):
        if ELL==1:
            gg=add({m:F(2,3)*c for m,c in tavg(Sp[j+k+1]).items()},{m:F(2,3)*c for m,c in tavg(mul(mul(Sp[j],Tp[k]),{(1,0,0):F(1),(0,1,0):F(-1)})).items()})
            bb=mul({(1,0):F(4,3)},mul(Q[j],Q[k]))
        else: gg=add({m:F(2,15)*c for m,c in tavg(Sp[j+k+2]).items()},{m:F(2,30)*c for m,c in tavg(mul(mul(Sp[j],Tp[k]),P2)).items()})
        if ELL==2: bb=mul({(2,0):F(4,15)},mul(Q[j],Q[k]))
        dd=add(gg,bb,-1); L[j][k]=L[k][j]=F(ev(dd))/2          # times sqrt(pi)
        X0[j][k]=X0[k][j]=sum(c*EV(a)*EV(b) for (a,b),c in dd.items())   # constant collision rate: E X_j X_k
# ---- explicit function: pairs (A,B) of Laurent polynomials, value sqrt(2/pi)(A e + B g), e'=g, g'=-v g
def d(p): return {k-1:c*k for k,c in p.items() if k}
def sh(p,n,c=1): return {k+n:c*x for k,x in p.items()}
def D(P): return (d(P[0]), add(add(d(P[1]),sh(P[1],1),-1),P[0]))
def lin(*t):
    r=({},{})
    for P,n,c in t: r=(add(r[0],sh(P[0],n,c)),add(r[1],sh(P[1],n,c)))
    return r
amax=N+1
Phi=[({1:F(1),-1:F(1)},{0:F(1)})]
for a in range(2*amax+2):
    f=Phi[-1]; f1=D(f); f2=D(f1)
    Phi.append(lin((f,2,1),(f,0,3),(f1,1,2),(f2,0,1),(f1,-1,2)))
J={}
def Jab(a,b):
    if (a,b) not in J:
        J[a,b]=Phi[a] if b==0 else lin((Jab(a,b-1),1,-1),(D(Jab(a,b-1)),0,-1))
    return J[a,b]
def m3(*t): return {k:F(c) for k,c in t}                # exponents (v, z, U)
o3={(0,0,0):F(1)}
v1sq=m3(((2,0,0),1),((1,1,0),2),((0,0,1),1)); Vsq=m3(((2,0,0),1),((1,1,0),1),((0,0,1),F(1,4)))
h1=add({k:3*c for k,c in pw(m3(((1,0,0),1),((0,1,0),1)),2,o3).items()},v1sq,-1)
hV=add({k:3*c for k,c in pw(m3(((1,0,0),1),((0,1,0),F(1,2))),2,o3).items()},Vsq,-1)
Vp=[pw(Vsq,n,o3) for n in range(N+1)]
if ELL==1: h1=m3(((1,0,0),2),((0,1,0),2)); hV=m3(((1,0,0),2),((0,1,0),1))   # doubled: divided by 2 below
Fk=[]
for k in range(N):
    p={(2*k,0,0):F(1)}
    t2={(a-ELL,b,c):x/2 for (a,b,c),x in mul(h1,pw(v1sq,k,o3)).items()}
    s={}
    for (a,b),x in Q[k].items(): s=add(s,{(i,j,l+b):y*x/F(4)**b for (i,j,l),y in Vp[a].items()})
    t3={(a-ELL,b,c):x for (a,b,c),x in mul(hV,s).items()}  # 2 * (1/2)
    p=add(add(p,t2),t3,-1)
    A,B={}, {}
    for (i,j,l),x in p.items():
        a,b=Jab(l,j); A=add(A,sh(a,i,x)); B=add(B,sh(b,i,x))
    Fk.append((A,B)); mem()                              # F_k = sqrt(2 pi)(A e + B g)
if DAMAGE: Fk[1][0][1]=Fk[1][0].get(1,0)+F(1,1000)
# full-line integrals on a contour avoiding 0 (integration by parts, no boundary terms)
from functools import lru_cache
def rec(base,step):
    c={0:base}
    def f(m):
        if m in c: return c[m]
        if m>0: r=step(m,f(m-1))
        else:   r=step.inv(m,f(m+1))
        c[m]=r; return r
    return f
def gm(m,s): # int v^{2m} exp(-s v^2/2) / sqrt(2 pi/s)
    r=F(1)
    if m>=0:
        for i in range(m): r*=F(2*i+1,s)
    else:
        for i in range(-1,m-1,-1): r*=F(s,2*i+1)
    return r
@lru_cache(None)
def e1(m,s): # int v^{2m+1} e g^s = [ 2m int v^{2m-1} e g^s + int v^{2m} g^{s+1} ]/s, unit sqrt(2 pi/(s+1))
    if m>=0: return ((2*m*e1(m-1,s) if m else 0)+gm(m,s+1))/s
    n=m+1                                                # solve for the lower one
    if n==0: raise ZeroDivisionError("log term")
    return (s*e1(n,s)-gm(n,s+1))/(2*n)
# int e g^s / v = sqrt(2 pi) asinh(1/sqrt s); for s=2 it is sqrt(2 pi/3) * LAM, LAM = sum_k 3^-k/(2k+1)
@lru_cache(None)
def e1t(m): # int v^{2m+1} e g^2 as (rational, coefficient of LAM), unit sqrt(2 pi/3)
    if m>=0: return (e1(m,2),F(0))
    if m==-1: return (F(0),F(1))
    n=m+1; p=e1t(n); return ((2*p[0]-gm(n,3))/(2*n),2*p[1]/(2*n))
@lru_cache(None)
def e2(m): # int v^{2m} e^2 g = (2m-1) int v^{2m-2} e^2 g + 2 int v^{2m-1} e g^2 ; units (2/3)(pi/2)^{3/2}, sqrt(2 pi/3), LAM*sqrt(2 pi/3)
    if m==0: return (F(1),F(0),F(0))
    if m>0: p=e2(m-1); t=e1t(m-1); return ((2*m-1)*p[0],(2*m-1)*p[1]+2*t[0],(2*m-1)*p[2]+2*t[1])
    n=m+1; p=e2(n); t=e1t(n-1); q=2*n-1; return (p[0]/q,(p[1]-2*t[0])/q,(p[2]-2*t[1])/q)
minA=min(min(A) for A,B in Fk if A); minB=min(min(B) for A,B in Fk if B)
def ip(j,k): # <g_j, F_k H>/sqrt(pi)
    A,B=Fk[k]; r=F(0)
    for n,c in A.items(): r+=c*e1((n+2*ELL+2+2*j-1)//2,1)       # unit sqrt(pi)
    for n,c in B.items(): r+=c*gm((n+2*ELL+2+2*j)//2,2)
    return r/W                                          # (1/15) sqrt(2/pi) (1/2) sqrt(2 pi) sqrt(pi) *...
print("sector %d; c below stands for %s"%(ELL,"c (viscosity)" if ELL==2 else "kappa (heat conductivity)"))
print("poles: A from v^%d, B from v^%d"%(minA,minB))
try:
    bad=sum(ip(j,k)!=L[j][k] for j in range(N) for k in range(N))
    print("matrix: pair form against explicit function, entries that differ: %d of %d"%(bad,N*N))
    if bad: print("  ratio 00:",ip(0,0)/L[0][0]); 
except ZeroDivisionError as e: print("matrix check:",e); bad=1
def solve(M,b):
    n=len(b); M=[r[:]+[x] for r,x in zip(M,b)]
    for i in range(n):
        assert M[i][i]!=0
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n+1): M[r][c]-=f*M[i][c]
    x=[F(0)]*n
    for i in reversed(range(n)): x[i]=(M[i][n]-sum(M[i][c]*x[c] for c in range(i+1,n)))/M[i][i]
    return x
def Em(n): # E v^{2n}
    r=F(1)
    for i in range(n): r*=2*i+3
    return r
def m0(k): return Em(k+2)/15 if ELL==2 else (Em(k+2)-5*Em(k+1))/6    # <source,g_k>
# ---- outward rational enclosures of pi, sqrt, LAM (integers only)
from math import isqrt
DIG=10**160
def lohi(x): n=(x.numerator*DIG)//x.denominator; return (F(n,DIG),F(n+1,DIG))
def isq(I): return (F(isqrt((I[0].numerator*DIG*DIG)//I[0].denominator),DIG),F(isqrt((I[1].numerator*DIG*DIG)//I[1].denominator)+1,DIG))
def atinv(q): # arctan(1/q), alternating
    s=F(0); k=0
    while True:
        t=F(1,(2*k+1)*q**(2*k+1)); s+=t if k%2==0 else -t; k+=1
        if t<F(1,DIG): return (s-t,s+t)
def im(I,J): c=[a*b for a in I for b in J]; return (min(c),max(c))
def ia(*T): return lohi2(sum(t[0] for t in T),sum(t[1] for t in T))
def lohi2(a,b): return (lohi(a)[0],lohi(b)[1])
def q(x): return (F(x),F(x))
def inv(I): assert I[0]>0; return (1/I[1],1/I[0])
a5,a239=atinv(5),atinv(239)
PI=ia(im(q(16),a5),im(q(-4),a239)); R3=isq(q(3)); RPI=isq(PI)
s=F(0); k=0
while F(1,3**k)>F(1,DIG): s+=F(1,3**k*(2*k+1)); k+=1
LAM=lohi2(s,s+F(3,2)*F(1,3**k))
gap=im(im(PI,q(F(1,8 if ELL==2 else 18))),isq(im(PI,q(F(1,2)))))             # (pi/8) sqrt(pi/2)
def show(x,up,n=17):
    m=(x.numerator*10**n)//x.denominator+(1 if up else 0); return "%d.%0*d"%(m//10**n,n,m%10**n)
if bad: sys.exit("REFUSED: the two derivations of the matrix differ")
import numpy as np
for n in range(1,NT+1):
    x=[F(0)]*K0+solve([r[K0:K0+n] for r in L[K0:K0+n]],[m0(k) for k in range(K0,K0+n)])     # phi = sum x_k g_k / sqrt(pi)
    cN=sum(x[k]*m0(k) for k in range(K0,K0+n))
    A,B={}, {}
    for k in range(K0,K0+n): A=add(A,Fk[k][0],x[k]); B=add(B,Fk[k][1],x[k])
    Q3=[F(0)]*3
    for i,a in A.items():
        for l,b in A.items():
            p=e2((i+l+2*ELL+2)//2)
            for h in range(3): Q3[h]+=a*b*p[h]
        for l,b in B.items():
            t=e1t((i+l+2*ELL+1)//2); Q3[1]+=2*a*b*t[0]; Q3[2]+=2*a*b*t[1]
    for i,a in B.items():
        for l,b in B.items(): Q3[1]+=a*b*gm((i+l+2*ELL+2)//2,3)
    # |L phi|^2 = (1/15)[ q1 pi/3 + (2/sqrt3)(q2 + q3 LAM) ]
    r2=ia(im(PI,q(Q3[0]/(3*W))),im(im(q(F(2,W)),inv(R3)),ia(q(Q3[1]),im(q(Q3[2]),LAM))),q(-1 if ELL==2 else F(-5,2)))
    low=im(q(cN),inv(RPI)); up=ia(low,im((max(r2[0],F(0)),r2[1]),inv(gap)))
    print("N=%2d  %s < c < %s  |r|^2 in [%.4e,%.4e] ratio %s"%(n,show(low[0],0),show(up[1],1),r2[0],r2[1],show(cN*(F(16,5) if ELL==2 else F(64,75)),0,10)))
    mem()
# ---- gap lemma, exact check of its input: Sonine polynomials are eigenfunctions of the constant-rate form
def son(k):
    r=[]
    for i in range(k+1):
        c=F((-1)**i,2**i*factorial(k-i)*factorial(i))
        for m in range(i+1,k+1): c*=F(2*m+2*ELL+1,2)
        r.append(c)
    return r+[F(0)]*(N-k-1)
Gr=[[Em(j+k+ELL)/W for k in range(N)] for j in range(N)]; miss=0; low1=[]
for k in range(N):
    lam=2*(1-F(2*k+3,(k+2)*(k+3))) if ELL==2 else F(2*k,k+2); v=son(k); low1.append(lam)
    miss+=any(sum(X0[j][i]*v[i] for i in range(N))!=lam*sum(Gr[j][i]*v[i] for i in range(N)) for j in range(N))
print("constant-rate eigenvalues: formula violated %d of %d; smallest used %s"%(miss,N,min(low1[K0:])))
Sn=[son(k) for k in range(K0,N)]; ap=lambda M,u,v: sum(u[i]*M[i][j]*v[j] for i in range(N) for j in range(N))
nr=[float(ap(Gr,u,u)) for u in Sn]
LS=np.array([[float(ap(L,u,v))*sqrt(pi)/sqrt(nr[i]*nr[j]) for j,v in enumerate(Sn)] for i,u in enumerate(Sn)])
print("smallest eigenvalue of L in the trial space (floating point; must exceed the gap bound): %.4f"%np.linalg.eigvalsh(LS)[0])
print("first matrix element/sqrt(pi) =",L[K0][K0]," gap bound > %s"%show(gap[0],0,6)," q(N) =",[str(z)[:24] for z in Q3]," peak MB %.0f"%mem())
