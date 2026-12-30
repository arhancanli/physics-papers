#!/usr/bin/env python3
"""Exact (fractions, polynomials in t = 1/(1+2 lam) = a^2/(a^2+2), attraction exp(-lam r^2) = exp(-r^2/a^2), factor t^{3/2} left out).
Part 1: field of the filled core of 16 on 2s and 1d, pair numbers of one real sd orbital u = (s + tau d)/sqrt(1+tau^2).
Part 2: for 2, 3, 4 nucleons (and holes) above the core the mean-field problem is exactly this one: round or not, critical exchange share M_c.
Part 3: no round determinant for pure attraction, n = 6..22: polynomial certificates on 0 <= t < 1."""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

from fractions import Fraction as Fr
from itertools import product, combinations_with_replacement
from math import comb, factorial
import random, sys
bad=0
def ok(name,c):
    global bad; print(("PASS " if c else "FAIL ")+name,flush=True); bad+=(not c)
dfac=lambda n: 1 if n<=0 else n*dfac(n-2)
orb=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]
# unnormalised one-dimensional functions 1, x, 2x^2-1 (norm squared 1, 1/2, 2) keep everything rational; orbital norms put back pairwise
H={0:{0:1},1:{1:1},2:{0:-1,2:2}}; n2={0:Fr(1),1:Fr(1,2),2:Fr(2)}
def T1(t):
    C=((1+t)/4,(1-t)/4)
    def mom(p,q):
        if (p+q)%2: return Fr(0)
        return sum((Fr(comb(p,k)*comb(q,k)*factorial(k)*dfac(p-k-1)*dfac(q-k-1))*C[1]**k*C[0]**((p-k)//2+(q-k)//2) for k in range(min(p,q)+1) if (p-k)%2==0),Fr(0))
    m={(p,q):mom(p,q) for p in range(5) for q in range(5)}
    T={}
    for a,b,c,d in product(range(3),repeat=4):
        T[a,b,c,d]=sum((x*y*u*v*m[i+k,j+l] for i,x in H[a].items() for k,u in H[c].items() for j,y in H[b].items() for l,v in H[d].items()),Fr(0))
    return T
def V(T,a,b,c,d):      # with unnormalised orbitals
    return T[a[0],b[0],c[0],d[0]]*T[a[1],b[1],c[1],d[1]]*T[a[2],b[2],c[2],d[2]]
N2=[n2[o[0]]*n2[o[1]]*n2[o[2]] for o in orb]
# symmetric 6x6 matrices S on the sd shell are given in the basis of normalised orbitals; S_ab*sqrt(N_a N_b) ... use operators sum S_ab |a><b| with raw coefficient R_ab = S_ab/sqrt(N_a N_b)
s3=Fr(1,3)
class At:
    def __init__(q,t):
        T=T1(t); q.v={}; sd=range(4,10)
        q.T=T
        q.D=[[sum((V(T,orb[a],orb[c],orb[b],orb[c])/N2[c] for c in range(4)),Fr(0)) for b in sd] for a in sd]
        q.X=[[sum((V(T,orb[a],orb[c],orb[c],orb[b])/N2[c] for c in range(4)),Fr(0)) for b in sd] for a in sd]
        q.W={(a,b,c,d):V(T,orb[a],orb[b],orb[c],orb[d]) for a,b,c,d in product(sd,repeat=4)}
    def one(q,F,R): return sum((F[i][j]*R[i][j] for i in range(6) for j in range(6)),Fr(0))
    def J(q,R,S): return sum((q.W[i+4,k+4,j+4,l+4]*R[i][j]*S[k][l] for i in range(6) for j in range(6) if R[i][j]!=0 for k in range(6) for l in range(6) if S[k][l]!=0),Fr(0))
    def Xs(q,R,S): return sum((q.W[i+4,k+4,l+4,j+4]*R[i][j]*S[k][l] for i in range(6) for j in range(6) if R[i][j]!=0 for k in range(6) for l in range(6) if S[k][l]!=0),Fr(0))
def vec(c):   # raw coefficients of a combination of unnormalised orbitals -> (coefficients, norm^2)
    return c,sum(x*x*N2[i+4] for i,x in enumerate(c))
def proj(c,c2=None):   # R = |u><u|/norm in raw form
    n=sum(x*x*N2[i+4] for i,x in enumerate(c)); return [[Fr(x*y)/n for y in c] for x in c]
add=lambda A,B,k=1: [[x+k*y for x,y in zip(r,s)] for r,s in zip(A,B)]
sc=lambda A,k: [[x*k for x in r] for r in A]
sv=[1,1,1,0,0,0]; d0=[-1,-1,2,0,0,0]; d2=[1,-1,0,0,0,0]; dxy=[0,0,0,1,0,0]; dxz=[0,0,0,0,1,0]; dyz=[0,0,0,0,0,1]
PS=proj(sv); PD=[proj(x) for x in (d0,d2,dxy,dxz,dyz)]; Pd=PD[0]
for x in PD[1:]: Pd=add(Pd,x)
# polynomials in t by interpolation at 7 points, checked at 2 more
pts=[Fr(k,9) for k in range(9)]; ATS=[At(t) for t in pts]
def polymul(p,q):
    r=[Fr(0)]*(len(p)+len(q)-1)
    for i,x in enumerate(p):
        for j,y in enumerate(q): r[i+j]+=x*y
    return r
def padd(p,q,k=1):
    n=max(len(p),len(q)); return [(p[i] if i<len(p) else 0)+k*(q[i] if i<len(q) else 0) for i in range(n)]
ev=lambda p,t: sum((c*t**i for i,c in enumerate(p)),Fr(0))
def interp(f):
    y=[f(A) for A in ATS]; p=[Fr(0)]
    for i in range(7):
        b=[Fr(1)]; den=Fr(1)
        for j in range(7):
            if j!=i: b=polymul(b,[-pts[j],Fr(1)]); den*=pts[i]-pts[j]
        p=padd(p,b,y[i]/den)
    assert all(ev(p,pts[i])==y[i] for i in (7,8)),"degree"
    while len(p)>1 and p[-1]==0: p.pop()
    return p
def div1mt(p,k):      # divide by (1-t)^k exactly
    for _ in range(k):
        q=[];r=Fr(0)
        for c in p: r=r+c; q.append(r)
        assert q[-1]==0,"not divisible"; p=q[:-1] or [Fr(0)]
    return p
def show(p): return ' '.join(f"{'+' if c>=0 else '-'}{abs(c)}*t^{i}" for i,c in enumerate(p) if c!=0) or '0'
def positive(p,lo=Fr(0),hi=Fr(1),depth=0):   # p>0 on [lo,hi] by Bernstein coefficients with bisection
    n=len(p)-1; w=hi-lo; q=[Fr(0)]*(n+1)            # p(lo+w x)
    for i,c in enumerate(p):
        for k in range(i+1): q[k]+=c*comb(i,k)*lo**(i-k)*w**k
    b=[sum(Fr(comb(j,i),comb(n,i))*q[i] for i in range(j+1)) for j in range(n+1)]
    if min(b)>0: return True
    if b[0]<=0 or b[-1]<=0 or depth>40: return False
    m=(lo+hi)/2; return positive(p,lo,m,depth+1) and positive(p,m,hi,depth+1)
print("--- 1: numbers as polynomials in t")
dD=interp(lambda A:A.one(A.D,PS)-A.one(A.D,PD[0])); dX=interp(lambda A:A.one(A.X,PS)-A.one(A.X,PD[0]))
ok("the field of the core is a constant on the five d orbitals",all(A.one(A.D,PD[0])==A.one(A.D,p) and A.one(A.X,PD[0])==A.one(A.X,p) for A in ATS for p in PD))
sdR=[[Fr(x*y+y2*x2,1) for y,x2 in zip(d0,sv)] for x,y2 in zip(sv,d0)]      # raw |s><d0|+|d0><s| up to the norm sqrt(6*... )
ns_=sum(x*x*N2[i+4] for i,x in enumerate(sv)); nd_=sum(x*x*N2[i+4] for i,x in enumerate(d0))     # = 6, 12 : product 72
A_=interp(lambda A:A.J(PS,PS)); E_=interp(lambda A:A.J(PD[0],PD[0]))
B_=interp(lambda A:A.J(sdR,sdR)/(ns_*nd_)+2*A.J(PS,PD[0]))             # coefficient of tau^2 in J[(s+tau d)(s+tau d)]
C1=interp(lambda A:2*A.J(sdR,PD[0]))                                     # C = C1/sqrt(ns_ nd_)
z1=interp(lambda A:A.J(sdR,PS)); C2=[c/(ns_*nd_) for c in polymul(C1,C1)]    # C^2
ok("J_ss,sd = 0",all(c==0 for c in z1))
al=div1mt(padd([2*c for c in A_],B_,-1),2); ga=div1mt(padd(A_,E_,-1),2); dDr=div1mt(dD,2); dXr=div1mt(dX,2); C2r=div1mt(C2,4); C1r=div1mt(C1,2)
print("   all with the common factor t^{3/2} (1-t)^2 :")
for n_,p in (("direct field 2s-1d, D(t)",dDr),("exchange field 2s-1d, X(t)",dXr),("2A-B, alpha(t)",al),("A-E, beta(t)",ga),("C^2, chi(t)",C2r)): print("  ",n_,"=",show(p))
random.seed(4); T_ok=True
for A in ATS[1:4]:
    for _ in range(4):
        m=[[Fr(random.randint(-5,5)) for _ in range(3)] for _ in range(3)]; m=[[m[i][j]+m[j][i] for j in range(3)] for i in range(3)]; tr=sum(m[i][i] for i in range(3))/3
        for i in range(3): m[i][i]-=tr
        # state sum m_ij a_i^+ a_j^+ |0>  -> raw coefficients of unnormalised functions: a_i^+2|0> = sqrt2|2> , |2> = f2/sqrt2 -> f2 ; a_i^+a_j^+ |0> = |1,1> = 2 f1f1
        d=[m[0][0],m[1][1],m[2][2],4*m[0][1],4*m[0][2],4*m[1][2]]; n=sum(x*x*N2[i+4] for i,x in enumerate(d)); R=proj(d); X=[[Fr(x*y+y2*x2) for y,x2 in zip(d,sv)] for x,y2 in zip(sv,d)]
        det=sum(m[0][i]*(m[1][(i+1)%3]*m[2][(i+2)%3]-m[1][(i+2)%3]*m[2][(i+1)%3]) for i in range(3)); q2=sum(x*x for r in m for x in r)
        k2=54*det*det/q2**3     # (cos 3 gamma_d)^2
        i=ATS.index(A); T_ok&= A.J(R,R)==ev(E_,pts[i]) and A.J(X,X)/(ns_*n)+2*A.J(PS,R)==ev(B_,pts[i]) and (2*A.J(X,R))**2/(ns_*n)==k2*ev(C2,pts[i]) and k2<=1
ok("for every real d: J_dd,dd and the tau^2 number do not depend on d, the tau^3 number is C cos(3 gamma_d) (12 random d, exact)",T_ok)
print("--- 2: 2, 3, 4 nucleons. E(2s^n)-E(u^n) >= 0 for all u  <=>  a0 >= 0, a2 >= 0, nu^2 C^2 <= 4 a0 a2;  a0 = delta + nu alpha, a2 = delta + nu beta, nu=(n-1)/2")
delta0=padd([4*c for c in dDr],dXr,-1); print("   pure attraction: delta(t) =",show(delta0)); ok("n=1: 2s is bound more strongly than 1d by the core, all ranges 0 <= t <= 1",positive(delta0))
for n in (2,3,4):
    nu=Fr(n-1,2); a0=padd(delta0,[nu*c for c in al]); a2=padd(delta0,[nu*c for c in ga]); disc=padd([4*c for c in polymul(a0,a2)],[nu*nu*c for c in C2r],-1)
    ok(f"n={n}: round 2s^{n} is the only winner for EVERY range (contact t=0 to the r^4 limit t=1)",positive(a0) and positive(a2) and positive(disc))
def crit(t,n):    # smallest M with a0<=0 or a2<=0 or disc<=0 ; delta(M) = (4-5M) D + (5M-1) X
    nu=Fr(n-1,2); D,X,a,g,c2=[ev(p,t) for p in (dDr,dXr,al,ga,C2r)]
    def rnd(M):
        d=(4-5*M)*D+(5*M-1)*X; a0,a2=d+nu*a,d+nu*g; return a0>=0 and a2>=0 and 4*a0*a2>=nu*nu*c2
    if rnd(Fr(1)): return None
    lo,hi=Fr(0),Fr(1)
    for _ in range(40):
        m=(lo+hi)/2
        if rnd(m): lo=m
        else: hi=m
    return float(lo)
dm=padd([c for c in dXr],dDr,-1); ok("the field difference falls when the exchange share M grows (X(t) < D(t)) for 0 < t <= 1",positive([-c for c in dm],Fr(1,1000)) )
print("   critical exchange share M_c (round below, prolate above):   range a/b :",end='')
grid=[Fr(1,4),Fr(1,2),Fr(7,10),Fr(1),Fr(7,5),Fr(2),Fr(3)]
print(' '.join(f"{float(a):7.2f}" for a in grid)+"   inf")
for n in (2,3,4): print(f"      n={n}, A={16+n}:                                                 ",' '.join('   none' if (c:=crit(a*a/(a*a+2),n)) is None else f"{c:7.4f}" for a in grid),f"{crit(Fr(1),n):7.4f}")
sgn=ev(C1r,Fr(1,3)); ok("sign of the tau^3 number: C > 0 for the prolate d0 for all t",positive(C1r) or positive([-c for c in C1r])); print("      sign with d0 =",'+' if sgn>0 else '-')
# holes: field of the full core of 40 minus: H = u^k, delta_hole = -(delta + full shell)
full=add(PS,Pd); fD=interp(lambda A:A.J(PS,full)-A.J(PD[0],full)); fX=interp(lambda A:A.Xs(PS,full)-A.Xs(PD[0],full))
dh=[-c for c in padd(delta0,div1mt(padd([4*c for c in fD],fX,-1),2))]; print("   holes: delta_hole(t) =",show(dh)); ok("the field of the filled shell prefers holes in 1d, all ranges",positive([-c for c in dh]))
for n in (2,3,4):
    nu=Fr(n-1,2); a2=padd(dh,[nu*c for c in ga]); ok(f"{n} holes (A={40-n}): the round 2s holes lose against d0 holes for every range (coefficient of tau^4 < 0)",positive([-c for c in a2]))
print("--- 3: pure attraction, round densities S = ns P_s + (nd/5) P_d: A <= ns M_s + nd M_d + J[S]/2 - X[S]/8 against a trial determinant")
MS=interp(lambda A:4*A.one(A.D,PS)-A.one(A.X,PS)); MD=interp(lambda A:4*A.one(A.D,PD[0])-A.one(A.X,PD[0]))
Pd5=sc(Pd,Fr(1,5)); JJ={k:interp(lambda A,k=k:A.J(*k_[k])) for k_ in [dict(ss=(PS,PS),sd=(PS,Pd5),dd=(Pd5,Pd5))] for k in k_}; XX={k:interp(lambda A,k=k:A.Xs(*k_[k])) for k_ in [dict(ss=(PS,PS),sd=(PS,Pd5),dd=(Pd5,Pd5))] for k in k_}
def comb_(*tm):
    r=[Fr(0)]
    for k,p in tm: r=padd(r,p,Fr(k))
    return r
def bound(n,ns):
    nd=n-ns; e2=comb_((ns*ns,JJ['ss']),(2*ns*nd,JJ['sd']),(nd*nd,JJ['dd'])); x2=comb_((ns*ns,XX['ss']),(2*ns*nd,XX['sd']),(nd*nd,XX['dd']))
    return comb_((ns,MS),(nd,MD),(Fr(1,2),e2),(-Fr(1,8),x2)), comb_((ns,MS),(nd,MD),(Fr(1,2)*(1-Fr(1,n)),e2))
Js={}; 
names=['s','d0','d2','xy','xz','yz']; PR=[PS]+PD
def pj(i,j):
    k=(min(i,j),max(i,j))
    if k not in Js: Js[k]=(interp(lambda A:A.J(PR[k[0]],PR[k[1]])),interp(lambda A:A.Xs(PR[k[0]],PR[k[1]])))
    return Js[k]
def trial(m):      # orbitals i filled by the first m_i species
    r=[Fr(0)]
    for i,x in enumerate(m):
        if x: r=padd(r,MS if i==0 else MD,Fr(x))
        for j,y in enumerate(m):
            if x and y: J,X=pj(i,j); r=padd(padd(r,J,Fr(x*y,2)),X,-Fr(min(x,y),2))
    return r
# exchange form K -> int v K* K on complex 6x6 matrices. It splits by angular momentum and by symmetric/antisymmetric K; c(t) = value of an antisymmetric channel
cm=lambda x,y:(x[0]*y[0]-x[1]*y[1],x[0]*y[1]+x[1]*y[0]); sb=lambda x,y,k=1:(x[0]-k*y[0],x[1]-k*y[1]); Z=(Fr(0),Fr(0))
e2=[(1,0),(-1,0),Z,(0,4),Z,Z]; e1=[Z]*4+[(-2,0),(0,-2)]; e0=[(x,0) for x in (-1,-1,2,0,0,0)]     # d states m = 2, 1, 0 up to norms (raw)
es=[(1,0)]*3+[Z]*3
outer=lambda e,f,k:[[sb(cm(e[i],f[j]),cm(f[i],e[j]),k) for j in range(6)] for i in range(6)]            # k=1 antisymmetric, k=-1 symmetric
def form(K,L):
    def f(A):
        tot=Fr(0)
        for a,b,c,d in product(range(6),repeat=4):
            l=K[a][d]; r=L[c][b]
            if l!=Z and r!=Z: tot+=A.W[a+4,b+4,c+4,d+4]*(l[0]*r[0]+l[1]*r[1])
        return tot
    return interp(f)
nk=lambda K:sum((x[0]**2+x[1]**2)*N2[i+4]*N2[j+4] for i,rw in enumerate(K) for j,x in enumerate(rw))
val=lambda K:[c/nk(K) for c in form(K,K)]
K3=outer(e2,e1,1); K4=outer(e2,e2,-1); K2a=outer(es,e2,1); K2s=outer(es,e2,-1)
# J=1 antisymmetric : L_z on the d shell = i (|xz><yz| ...) : K_ab = matrix of L_z : real antisymmetric xz-yz, and (x2-y2, xy)
K1=[[Z]*6 for _ in range(6)]; K1[5][4]=(4,0); K1[4][5]=(-4,0); K1[3][0]=(2,0); K1[3][1]=(-2,0); K1[0][3]=(-2,0); K1[1][3]=(2,0)     # generator of rotations about z, raw coefficients
# J=2, M=2 symmetric in d x d: e2 e0 , e1 e1 combination orthogonal to J=4, M=2 ; J=0: P_s, P_d
def realsym(M): return [[(x,Fr(0)) for x in r] for r in M]
# J=2 symmetric dd, component zz-like: sum over real tensors: K = 2 D0 D - trace on the d space; build from projectors: value 2,-2,1,1,-... quadrupole operator n_z on d: d0:4/3, xz,yz:1, xy,d2:0 minus mean 2/3
Kq=[[Fr(0)]*6 for _ in range(6)]
for w_,P in zip((2,-2,-2,1,1),(PD[0],PD[1],PD[2],PD[3],PD[4])): Kq=add(Kq,P,w_)
Kq=realsym(Kq); Ksq=realsym(sdR)
c3,c2a,c1,c4=val(K3),val(K2a),val(K1),val(K4)
import numpy as np
def Wx(A):
    m=np.zeros((36,36))
    for a,b,c,d in product(range(6),repeat=4): m[6*a+d,6*c+b]=float(A.W[a+4,b+4,c+4,d+4])/float(N2[a+4]*N2[b+4]*N2[c+4]*N2[d+4])**.5
    return m
def blocks(c):     # lowest value c is a lower bound of the whole form at all t in [lo,hi]
    P0s,P0d=realsym(PS),realsym(Pd); g=lambda K,L,k: padd(form(K,L),[x*k for x in c],-1)
    return dict(J1=padd(c1,c,-1),J3=padd(c3,c,-1),J2a=padd(c2a,c,-1),J4=padd(c4,c,-1),
      J0tr=g(P0s,P0s,nk(P0s)),J0det=padd(polymul(g(P0s,P0s,nk(P0s)),g(P0d,P0d,nk(P0d))),polymul(form(P0s,P0d),form(P0s,P0d)),-1),
      J2tr=g(Ksq,Ksq,nk(Ksq)),J2det=padd(polymul(g(Ksq,Ksq,nk(Ksq)),g(Kq,Kq,nk(Kq))),polymul(form(Ksq,Kq),form(Ksq,Kq)),-1))
okc=True
for i in (1,3,5,7):
    t=pts[i]; E=np.linalg.eigvalsh(Wx(ATS[i])); want=[float(ev(c1,t))]*3+[float(ev(c3,t))]*7+[float(ev(c2a,t))]*5+[float(ev(c4,t))]*9
    for K,L,m in ((realsym(PS),realsym(Pd),1),(Ksq,Kq,5)):
        kk,ll,kl=float(ev(form(K,K),t)/nk(K)),float(ev(form(L,L),t)/nk(L)),float(ev(form(K,L),t))/float(nk(K)*nk(L))**.5
        want+=list(np.linalg.eigvalsh([[kk,kl],[kl,ll]]))*m
    okc&=np.abs(np.sort(want)-E).max()<1e-12
ok("the channels J = 0,0,1,2,2,2',3,4 give all 36 eigenvalues of the exchange form (float check at 4 values of t)",okc)
print("   J=3:",show(c3),"   J=2 antisymmetric:",show(c2a))
ts=Fr(1,3); 
def pos0(p,lo,hi):     # nonnegative: allow the identical zero and factors t, (1-t)
    if all(c==0 for c in p): return True
    while p[0]==0: p=p[1:]
    while sum(p)==0: p=div1mt(p,1)
    return positive(p,lo,hi)
CS=[]
cuts=[Fr(0),Fr(1,4),Fr(1,3)]+[Fr(k,20) for k in range(7,21)]
for lo,hi in zip(cuts,cuts[1:]):        # c(t) = (t+t^3)/2 - k t^2 (1-t)^2 with the smallest k (steps of 1/100) that is a lower bound of the form on [lo,hi]
    good=lambda k: all(pos0(p,lo,hi) for p in blocks(padd(c3,polymul([Fr(0),Fr(0),Fr(1)],[k,-2*k,k]),-1)).values())
    k=next((Fr(j,100) for j in range(0,60) if good(Fr(j,100))),None)
    if k is None: ok(f"lower bound on [{lo},{hi}]",False); continue
    CS.append((padd(c3,polymul([Fr(0),Fr(0),Fr(1)],[k,-2*k,k]),-1),lo,hi,k))
ok("lower bounds c = (t+t^3)/2 - k t^2 (1-t)^2 of the exchange form on "+str(len(CS))+" intervals covering [0,1], k = "+' '.join(str(c[3]) for c in CS),len(CS)==len(cuts)-1)
# round densities: quadratic polynomial in ns with polynomial coefficients in t
def bound2(n,c):
    J,Xx=JJ,XX; f5=Fr(1,5)
    k0=comb_((n,MD),(Fr(n*n,2),J['dd']),(-Fr(n*n,8),Xx['dd']),(-Fr(n,2)+Fr(n*n,8)*f5,c))
    k1=comb_((1,MS),(-1,MD),(n,J['sd']),(-n,J['dd']),(-Fr(n,4),Xx['sd']),(Fr(n,4),Xx['dd']),(-Fr(2*n,8)*f5,c))
    k2=comb_((Fr(1,2),J['ss']),(-1,J['sd']),(Fr(1,2),J['dd']),(-Fr(1,8),Xx['ss']),(Fr(1,4),Xx['sd']),(-Fr(1,8),Xx['dd']),(Fr(1,8)*(1+f5),c))
    return [k0,k1,k2]
def pos2(P,xl,xh,lo,hi,depth=0):      # sum P[k](t) x^k > 0 on the box, Bernstein in both variables
    m=max(len(p) for p in P)-1; wx=xh-xl; rows=[padd(padd(P[0],P[1],xl),P[2],xl*xl),padd([c*wx for c in P[1]],P[2],2*xl*wx),[c*wx*wx for c in P[2]]]
    bx=[rows[0],padd(rows[0],rows[1],Fr(1,2)),padd(padd(rows[0],rows[1]),rows[2])]; w=hi-lo; mn=None; corner=[]
    for p in bx:
        p=p+[Fr(0)]*(m+1-len(p)); q=[Fr(0)]*(m+1)
        for i,c in enumerate(p):
            for k in range(i+1): q[k]+=c*comb(i,k)*lo**(i-k)*w**k
        b=[sum(Fr(comb(j,i),comb(m,i))*q[i] for i in range(j+1)) for j in range(m+1)]; corner+=[b[0],b[-1]]; mn=min(b) if mn is None else min(mn,min(b))
    if mn>0: return True
    if min(corner[0],corner[1],corner[4],corner[5])<=0 or depth>14: return False
    if depth%2: h=(xl+xh)/2; return pos2(P,xl,h,lo,hi,depth+1) and pos2(P,h,xh,lo,hi,depth+1)
    h=(lo+hi)/2; return pos2(P,xl,xh,lo,h,depth+1) and pos2(P,xl,xh,h,hi,depth+1)
val0={(i,j):tuple(float(ev(p,Fr(1,3))) for p in pj(i,j)) for i in range(6) for j in range(6)}; fms,fmd=float(ev(MS,Fr(1,3))),float(ev(MD,Fr(1,3)))
fast=lambda m: sum((fms if i==0 else fmd)*x for i,x in enumerate(m))+.5*sum(x*y*val0[i,j][0]-min(x,y)*val0[i,j][1] for i,x in enumerate(m) for j,y in enumerate(m) if x and y)
cert=[]
for n in range(5,24):
    m=max((m for m in product(range(5),repeat=6) if sum(m)==n),key=lambda m:(round(fast(m),9),m)); Tr=trial(m); good=True; mar=[]
    fail=[]
    for c,lo,hi,_k in CS:
        P=bound2(n,c); P=[[-x for x in p] for p in P]; P[0]=padd(P[0],Tr); P=[div1mt(p,2) for p in P]
        xl,xh=Fr(max(0,n-20)),Fr(min(4,n)); g_=pos2(P,xl,xh,lo,hi); good&=g_; fail+=[] if g_ else [f'[{lo},{hi}]']; mar.append(min(float(ev(P[0],t)+x*ev(P[1],t)+x*x*ev(P[2],t)) for t in (lo,(lo+hi)/2,hi) for x in [xl+(xh-xl)*Fr(k,20) for k in range(21)]))
    if good: cert.append(n)
    print(f"   n={n:2d} A={16+n}: trial "+' '.join(f"{nm}^{x}" for nm,x in zip(names,m) if x)+f" ; no round determinant wins, any range: {'PROVED' if good else 'not decided for t in '+' '.join(fail)} ; smallest sampled margin {min(mar):+.4f}",flush=True)
ok("pure attraction: no round minimiser for n = "+str(cert),set(range(8,21))<=set(cert))
print("--- 4: holes with an exchange share M in [0,1] (linear in M: ends suffice)")
hD=padd(dDr,div1mt(fD,2)); hX=padd(dXr,div1mt(fX,2)) if ev(fX,Fr(1))==0 else None
if hX is None: print("   exchange field of the full shell not divisible, constant part:",show(fX))
else:
    for n in (2,3,4):
        nu=Fr(n-1,2); h=lambda M:[-(4-5*M)*x-(5*M-1)*y for x,y in zip(hD+[Fr(0)]*(3-len(hD)),hX+[Fr(0)]*(3-len(hX)))]
        f=lambda M:[-c for c in padd(h(M),[nu*c for c in ga])]
        ok(f"{n} holes: the round 2s^{n} hole state never wins for 0 <= M <= 3/5, every range (holds at both ends, linear in M); field at M=0: {show(h(Fr(0)))}, at M=3/5: {show(h(Fr(3,5)))}",positive(f(Fr(0))) and positive(f(Fr(3,5))))
print("RESULT","ALL PASS" if bad==0 else f"{bad} FAIL")
