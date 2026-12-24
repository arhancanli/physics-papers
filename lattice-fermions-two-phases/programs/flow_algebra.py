# Test of the algebra of Section 7 (Lemma 7.1 iterated over three scales) in the Grassmann algebra of n = 3 sites, generic complex matrices, generic even V.
# usage: flow_algebra.py [control]; with the word control the matrix K is used in place of (1-KG)^{-1}K, and the identity must fail.
import numpy as np, itertools, math, sys
CONTROL=len(sys.argv)>1
rng=np.random.default_rng(7); n=3; N=2*n   # generators 0..n-1 = psi_x, n..2n-1 = psibar_x
dim=1<<N
def mul(a,b):
    r=np.zeros(dim,complex)
    ia=np.nonzero(a)[0]; ib=np.nonzero(b)[0]
    for i in ia:
        for j in ib:
            if i&j: continue
            s=0; t=i>>1
            while t: s+=bin(t&j).count('1'); t>>=1
            r[i|j]+=(-1)**s*a[i]*b[j]
    return r
def one(): e=np.zeros(dim,complex); e[0]=1; return e
def gexp(a):
    c=a[0]; a=a.copy(); a[0]=0; r=one(); t=one()
    for k in range(1,N//2+1): t=mul(t,a)/k; r=r+t
    return r*np.exp(c)
def glog(a):
    c=a[0]; b=a/c; b[0]=0; r=np.zeros(dim,complex); t=one()
    for k in range(1,N//2+1): t=mul(t,b); r=r+(-1)**(k+1)*t/k
    r[0]=np.log(c); return r
def der(a,g):  # left derivative
    r=np.zeros(dim,complex)
    for i in np.nonzero(a)[0]:
        if (i>>g)&1: r[i^(1<<g)]+=(-1)**bin(i&((1<<g)-1)).count('1')*a[i]
    return r
def gauss(C,F):  # int dmu_C(zeta) F(phi+zeta), <zeta_x zetabar_y> = C[x,y]: exp(sum C_xy d/dzetabar_y d/dzeta_x)
    r=F.copy(); t=F.copy()
    for k in range(1,n+1):
        s=np.zeros(dim,complex)
        for x in range(n):
            for y in range(n): s+=C[x,y]*der(der(t,x),n+y)
        t=s/k; r=r+t
    return r
def quad(Q):  # - psibar Q psi
    r=np.zeros(dim,complex)
    for x in range(n):
        for y in range(n):
            a=np.zeros(dim,complex); a[1<<(n+x)]=1; b=np.zeros(dim,complex); b[1<<y]=1; r-=Q[x,y]*mul(a,b)
    return r
def subst(F,A,B):  # psi -> A psi, psibar -> psibar B
    img=[]
    for g in range(n): v=np.zeros(dim,complex); [v.__setitem__(1<<y,A[g,y]) for y in range(n)]; img.append(v)
    for g in range(n): v=np.zeros(dim,complex); [v.__setitem__(1<<(n+y),B[y,g]) for y in range(n)]; img.append(v)
    r=np.zeros(dim,complex)
    for i in np.nonzero(F)[0]:
        t=one()
        for g in range(N):
            if (i>>g)&1: t=mul(t,img[g])
        r+=F[i]*t
    return r
def split(F):
    K=np.zeros((n,n),complex)
    for x in range(n):
        for y in range(n): K[x,y]=-(der(der(F,n+x),y))[0]
    # der order: d/dpsi_y d/dpsibar_x of (-K_xy psibar_x psi_y) = -K_xy
    R=F.copy()
    for i in range(dim):
        if bin(i).count('1')<4: R[i]=0
    return F[0],K,R
I=np.eye(n); inv=np.linalg.inv
cr=lambda s: s*(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))
# sanity: covariance sign, S from exp(-psibar D psi)
D=cr(1)+2*I; C0=inv(D)
F=np.zeros(dim,complex); a=one()*0; a[1<<0]=1; b=one()*0; b[1<<(n+1)]=1; t=gauss(C0,mul(a,b)); print('covariance sign ok',abs(t[0]-C0[0,1])<1e-12)
V=np.zeros(dim,complex)
for i in range(dim):
    up=bin(i&((1<<n)-1)).count('1'); dn=bin(i>>n).count('1')
    if up==dn and up>=2: V[i]=0.3*(rng.normal()+1j*rng.normal())
Cs=[cr(.4) for _ in range(3)]
Sig=np.zeros((n,n),complex); Lj=I+0j; Lr=I+0j; W=V.copy(); err=[]
for j in range(3):
    Clt=sum(Cs[:j],np.zeros((n,n),complex)); C1=Clt+Cs[j]
    Lt=inv(I+C1@Sig); Ltr=inv(I+Sig@C1); Gam=Lt@Cs[j]@Lr
    Wp=glog(gauss(Gam,gexp(W))); c0,K,W4=split(Wp)
    Gg=Lt@C1; Kh=K if CONTROL else inv(I-K@Gg)@K; Sig2=Sig+Kh
    W=subst(W4,I+Gg@Kh,I+Kh@Gg); Sig=Sig2; Lj=inv(I+C1@Sig); Lr=inv(I+Sig@C1)
    direct=glog(gauss(C1,gexp(V))); claim=quad(Sig@Lj)+subst(W,Lj,Lr)
    d=direct-claim; d[0]=0; err.append((abs(d).max(),abs(direct[1:]).max()))
Q=Sig@Lj; Sfull=C1-C1@Q@C1; Sdir=inv(inv(C1)+Sig)
print('scale errors',['%.1e of %.2f'%e for e in err],'S=(C^-1+Sigma)^-1 err %.1e'%abs(Sfull-Sdir).max())
ok=max(e[0] for e in err)<1e-9; print('RESULT control: the identity fails without the inverse:',not ok) if CONTROL else print('RESULT flow algebra','PASS' if ok else 'FAIL')
