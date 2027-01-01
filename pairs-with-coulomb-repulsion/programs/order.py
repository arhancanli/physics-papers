# Order of the bosons for 0 <= r <= 2.07 in exact rational arithmetic (section 6 of the paper).
# m_*^2(r) = lam/4+(1-lam)(e_T-eps)/12-((e_T+eps+a/2+a r e_T/12) J)^(1/2), eps = alpha r/8, lam = 1/2, a = 9/10.
# J = (1/48) int P(gamma)/(1-gamma) with a polynomial P >= (lam+(1-lam)gamma)_+^2/(1+a gamma) on [-1,1], equality at gamma = 1.
# From outside: Watson's closed form of int 1/(1-gamma) and erfc, exp, Gamma of the library mpmath.
import itertools, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from common import check, finish
from fractions import Fraction as Q
from math import comb, sqrt
import numpy as np, mpmath as mp
from scipy.optimize import linprog
def madelung():                     # alpha = - sum_{z != 0} (-1)^z/|z| : Ewald with eta=1, 30 digits, explicit tails
    mp.mp.dps=30; N=9; s=mp.mpf(0)
    for z in itertools.product(range(-N,N+1),repeat=3):
        n=z[0]**2+z[1]**2+z[2]**2
        if n: s+=(-1)**(sum(z)%2)*mp.erfc(mp.sqrt(n))/mp.sqrt(n)
    k=mp.mpf(0)
    for z in itertools.product(range(-4,4),repeat=3):
        g=4*mp.pi**2*sum((mp.mpf(u)+mp.mpf(1)/2)**2 for u in z); k+=4*mp.pi/g*mp.exp(-g/4)
    # tails: shell max|z_i|=n has 24n^2+2 points, each <= exp(-n^2); reciprocal shell max = n+1/2, n>=4: 24(n+1)^2+2 points, each <= exp(-pi^2 (n+1/2)^2)
    tail=sum((24*n*n+2)*mp.exp(-n*n) for n in range(N+1,40))*1.01+sum((24*(n+1)**2+2)*mp.exp(-mp.pi**2*(n+.5)**2) for n in range(4,20))*1.01
    return 2/mp.sqrt(mp.pi)-s-k, tail
def watson():                       # int 1/(1-gamma) = sqrt6/(32 pi^3) Gamma(1/24)Gamma(5/24)Gamma(7/24)Gamma(11/24) * 3 /3 (Watson 1939)
    mp.mp.dps=30; G=mp.gamma; return 3*mp.sqrt(6)/(96*mp.pi**3)*G(mp.mpf(1)/24)*G(mp.mpf(5)/24)*G(mp.mpf(7)/24)*G(mp.mpf(11)/24)
AL,TAIL=madelung(); W0=watson()
ALPHA=Q(int(mp.floor((AL+TAIL)*10**9))+1,10**9); WAT=Q(int(mp.floor(W0*10**9))+1,10**9)
def walks(n):                       # closed walks of n steps on Z^3 / 6^n = int gamma^n
    if n%2: return Q(0)
    k=n//2; s=0
    for i in range(k+1):
        for j in range(k-i+1): s+=comb(n,2*i)*comb(n-2*i,2*j)*comb(2*i,i)*comb(2*j,j)*comb(2*(k-i-j),k-i-j)
    return Q(s,6**n)
def bern_nonneg(c,lo,hi,depth=0):   # polynomial c (power basis) >= 0 on [lo,hi]: Bernstein coefficients and bisection, exact
    n=len(c)-1; w=hi-lo; d=[Q(0)]*(n+1)
    for i,ci in enumerate(c):
        for j in range(i+1): d[j]+=ci*comb(i,j)*lo**(i-j)*w**j
    b=[sum(Q(comb(k,j),comb(n,j))*d[j] for j in range(k+1)) for k in range(n+1)]
    if min(b)>=0: return True
    if depth>12 or b[0]<0 or b[-1]<0: return False
    mid=(lo+hi)/2; return bern_nonneg(c,lo,mid,depth+1) and bern_nonneg(c,mid,hi,depth+1)
def mul(p,q):
    r=[Q(0)]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        for j,b in enumerate(q): r[i+j]+=a*b
    return r
def add(p,q,s=1): n=max(len(p),len(q)); return [(p[i] if i<len(p) else Q(0))+s*(q[i] if i<len(q) else Q(0)) for i in range(n)]
def div1m(p):
    q=[]; c=Q(0)
    for x in p[:-1]: c+=x; q.append(c)
    assert c+p[-1]==0; return q
def J(lam,a,deg=12):
    P1=1/(1+a); x=np.cos(np.linspace(0,np.pi,1500)); x=x[x<.9999]; F=np.maximum(float(lam)+(1-float(lam))*x,0)**2/(1+float(a)*x)
    mom=[walks(n) for n in range(deg+2)]; A=np.polynomial.chebyshev.chebvander(x,deg-1); B=(float(P1)-F)/(1-x)
    ch=[np.polynomial.chebyshev.cheb2poly([0]*k+[1]) for k in range(deg)]; obj=[-sum(ck*float(mom[i]) for i,ck in enumerate(c)) for c in ch]
    s=linprog(obj,A_ub=A,b_ub=B-1e-5,bounds=[(None,None)]*deg,method='highs'); R=np.zeros(deg)
    for k,c in enumerate(ch): R[:len(c)]+=s.x[k]*c
    R=[Q(float(v)).limit_denominator(10**8) for v in R]; P=add([P1],mul([Q(1),Q(-1)],R),-1)
    lin=[lam,1-lam]; D=div1m(add(mul(P,[Q(1),a]),mul(lin,lin),-1)); z=-lam/(1-lam)
    assert bern_nonneg(D,z,Q(1)), "majorant fails right"; assert bern_nonneg(P,Q(-1),z), "majorant fails left"
    return (P1*WAT-sum(r*mom[i] for i,r in enumerate(R)))/48
def cube():                         # exact energy of a rational trial vector on the cube; product over cubes
    X=list(itertools.product((0,1),repeat=3)); D=256; st=np.arange(D); occ=(st[:,None]>>np.arange(8))&1; H=np.zeros((D,D)); S=np.zeros((D,D))
    for i in range(8):
        S[st^(1<<i),st]+=.5
        for j in range(i):
            q=sum(abs(u-v) for u,v in zip(X[i],X[j])); H[st,st]+=1.3/np.sqrt(q)*(occ[:,i]-.5)*(occ[:,j]-.5)
            if q==1: k=st[occ[:,i]!=occ[:,j]]; H[k^(1<<i)^(1<<j),k]-=1
    m=.45
    for _ in range(300): w,v=np.linalg.eigh(H-6*m*S); p=v[:,0]; m=abs(p@S@p)/8
    p=np.abs(p); p=p+p[::-1]; w=[Q(int(round(1e5*x))) for x in p/p.max()]      # symmetric under full <-> empty: mean charge 0
    nn=sum(x*x for x in w); K=Q(0); M=Q(0); C={1:Q(0),2:Q(0),3:Q(0)}
    for s in range(D):
        for i in range(8):
            M+=w[s]*w[s^(1<<i)]/2
            for j in range(i):
                q=sum(abs(u-v) for u,v in zip(X[i],X[j])); oi,oj=(s>>i)&1,(s>>j)&1; C[q]+=w[s]**2*(Q(1,4) if oi==oj else Q(-1,4))
                if q==1 and oi!=oj: K+=w[s]*w[s^(1<<i)^(1<<j)]
    K/=nn; M/=8*nn; C={q:c/nn for q,c in C.items()}; k0=(K+24*M*M)/8
    inv={1:(Q(1),Q(1)),2:(Q(7071,10000),Q(7072,10000)),3:(Q(5773,10000),Q(5774,10000))}
    return k0,-sum(max(c*inv[q][0],c*inv[q][1]) for q,c in C.items())/8
def sq_up(x): r=Q(int(sqrt(float(x))*10**9)+2,10**9); assert r*r>=x; return r
def phi(r0,r1,lam,a,JJ,k0,w0):      # lower bound of m_*^2 for all r in [r0,r1]
    e0,e1=k0+r0*w0,k0+r1*w0; eps=ALPHA*r1/8; return lam/4+(1-lam)*(e0-eps)/12-sq_up((e1+eps+a/2+a*r1*e1/12)*JJ)
AL_, LAM, A_ = ALPHA, Q(1,2), Q(9,10)
print("Madelung number %s (tail < %s), Watson's integral %s" % (mp.nstr(AL,14), mp.nstr(TAIL,2), mp.nstr(W0,13)))
k0, w0 = cube(); print("trial state: e_T(r) >= %.6f + %.6f r (exact rational numbers)" % (float(k0), float(w0)))
JJ = J(LAM, A_); J0 = J(Q(0), Q(0)); print("J(1/2, 9/10) <= %.7f, J(0, 0) <= %.7f" % (float(JJ), float(J0)))
step = Q(1,200); R0 = [step*i for i in range(414)]
check("m_*^2(r) > 0 on all 414 intervals of length 1/200 from r = 0 to r = 2.07", all(phi(r, r+step, LAM, A_, JJ, k0, w0) > 0 for r in R0))
# the bound increases with e: (J/C)^(1/2) (1+a r/12) < (1-lam)/6, C the bracket at e = e_T, eps = eps_r; on each interval the worst end is taken
check("the bound for m^2 increases with the energy e on the same intervals", all(JJ*(1+A_*(r+step)/12)**2*36 < (1-LAM)**2*(k0+r*w0+(ALPHA-Q(1,10**8))*r/8+A_/2+A_*r*(k0+r*w0)/12) for r in R0))
print("   m_*^2 at least: "+", ".join("%.4f (r=%s)" % (float(phi(x,x,LAM,A_,JJ,k0,w0)), float(x)) for x in (Q(0), Q(1,2), Q(1), Q(3,2), Q(2), Q(207,100))))
for m, want in ((2, Q(291,100)), (3, Q(408,100)), (4, Q(471,100)), (8, Q(574,100))):
    S2 = Q(m*m,4); good = True; r = Q(0)
    while r < want:
        r += Q(1,100); eps = ALPHA*r*S2/2; x = (6*S2-eps)/12; good = good and x > 0 and x*x > (6*S2+eps)*J0
    check("%d site orbitals: order for 0 <= r <= %.2f" % (m, float(want)), good)
check("one orbital at r = 3 is refused", not phi(Q(3),Q(3),LAM,A_,JJ,k0,w0) > 0, True)
check("one orbital at r = 200 (nearly a classical crystal) is refused", not phi(Q(200),Q(200),LAM,A_,JJ,k0,w0) > 0, True)
check("the constant 1/2 as a majorant of x^2 on [0,1] is refused", not bern_nonneg(add([Q(1,2)],[Q(0),Q(0),Q(1)],-1),Q(0),Q(1)), True)
finish()
