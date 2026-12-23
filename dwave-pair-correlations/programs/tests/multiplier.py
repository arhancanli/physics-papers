# Section 7.3 (fixed multiplier) and the formulas (4.10), (4.11) tested on small systems. Written by an AI system that had no part in the paper.  Expected memory < 400 MB; stops itself above 600 MB.
import numpy as np, itertools, resource, sys
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import eigsh
rng=np.random.default_rng(20261223); BAD=0
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>600: print("RESULT FAIL memory",m); sys.exit(1)
    return m
def say(ok,txt):
    global BAD
    BAD+=0 if ok else 1; print(("ok   " if ok else "BAD  ")+txt)
# ---- A. kernel lemma
n=400000; sp,sq=rng.uniform(-1,1,(2,n)); rat=np.exp(rng.uniform(-np.log(33.97),np.log(33.97),n)); Bq=np.exp(rng.uniform(-20,20,n)); Bp=Bq*rat
d=((sp*Bp+sq*Bq)*(sp+sq)-4*sp*sq*np.sqrt(Bp*Bq))/(sp*sp*Bp+sq*sq*Bq)
say(d.min()>-1e-12,f"A kernel lemma, ratio<=33.97: smallest relative difference {d.min():.2e}")
r=np.sqrt(36.0); fp,fq=1.,-1.; val=(fp-fq)**2+fp*fq*(r+1/r-2); val2=(fp-fq)**2+fp*fq*(np.sqrt(33.97)+1/np.sqrt(33.97)-2)
say(val<0<=val2,f"A control: ratio 36 violates ({val:.4f}), ratio 33.97 does not ({val2:.5f})")
# ---- B. tangent of the quadratic form, any a_p>=0, window v>=0, torus 4^3
L=4;V=L**3; pts=np.array(list(itertools.product(range(L),repeat=3))); ph=np.exp(1j*2*np.pi/L*(pts@pts.T))
idx={tuple(p):i for i,p in enumerate(pts)}; diff=np.array([[idx[tuple((p-q)%L)] for q in pts] for p in pts]); s=np.sin(2*np.pi/L*(pts[:,0]+0.3)) # shifted momenta: twisted torus, sin of both signs, none zero
def slackB(v,mu,B,ash):
    Phi=np.abs(ph@v)**2/np.sum(v*v); K=Phi[diff]; be=s*B; f=s*np.sqrt(B); h=f*ash
    lhs=np.einsum('p,q,pq',mu,mu,K*(be[:,None]+be[None,:])*(s[:,None]+s[None,:]))
    return lhs-(8*np.sum(mu*f*(K@h)/V)-4/V*np.sum(h*h)), lhs
lo=9;bad=0
for t in range(3000):
    mu=rng.exponential(1,V)**rng.integers(1,5); mu/=mu.sum()*2; B=np.exp(rng.uniform(-1.76,1.76,V)); ash=V*mu*np.exp(rng.normal(0,.5,V)) if t%2 else rng.exponential(1,V)
    a,b=slackB(rng.random(V)**3,mu,B,ash); lo=min(lo,a/(abs(b)+1e-9))
say(lo>-1e-10,f"B tangent bound for Re Omega(X J_v), 3000 random (a_p, B, a#, v>=0): smallest slack {lo:.2e}")
# sharp case: v depends on x_2,x_3 only, B on p_1 only -> p_1=q_1, the kernel lemma is an equality, only the tangent step is left; a_p with a part along the lowest eigenvector of Phi(p-q), a# constant: then v of both signs must break the FULL bound
B1=np.exp(np.sin(2*np.pi/L*pts[:,0])); mu=np.ones(V)/(2*V); f=s*np.sqrt(B1)
def sharp(v0,eps):
    v=v0[pts[:,1],pts[:,2]]; K=(np.abs(ph@v)**2/np.sum(v*v))[diff]; ev,W=np.linalg.eigh(K); e=W[:,0]; m2=mu+eps*e/f; return ev[0],m2.min(),slackB(v,m2,B1,np.full(V,.5))[0]
pos=[sharp(rng.random((L,L))**2,2e-3) for _ in range(200)]; neg=[sharp(rng.choice([-1.,1.],(L,L))+.2,2e-3) for _ in range(200)]
say(min(x[1] for x in pos+neg)>0 and min(x[2] for x in pos)>-1e-12,f"B sharp case, v>=0, 200 windows: slack between {min(x[2] for x in pos):.1e} and {max(x[2] for x in pos):.1e}")
nb=[x for x in neg if x[0]<-1e-6]; say(len(nb)>50 and all(x[2]<0 for x in nb),f"B control: v of both signs with a negative eigenvalue of Phi(p-q) ({len(nb)} of 200): the full bound is violated in {sum(x[2]<0 for x in nb)} (lowest eigenvalue {min(x[0] for x in nb):.2f})")
# ---- C. exact ground states of the XXZ magnet, one copy
def sector(V,N):
    st=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(V),N)],dtype=np.int64); st.sort(); return st
def ham(st,bonds,g):
    n=len(st); D=np.zeros(n); R=[];C=[]
    for (i,j) in bonds:
        bi=(st>>i)&1; bj=(st>>j)&1; D+=-2*g*(bi-.5)*(bj-.5); k=np.nonzero(bi!=bj)[0]; R.append(np.searchsorted(st,st[k]^((1<<i)|(1<<j)))); C.append(k)
    R=np.concatenate(R+[np.arange(n)]);C=np.concatenate(C+[np.arange(n)]); return csr_matrix((np.concatenate([-np.ones(len(R)-n),D]),(R,C)),shape=(n,n))
def low(st,bonds,g):
    H=ham(st,bonds,g)
    if len(st)<60: w,u=np.linalg.eigh(H.toarray()); return w[0],u[:,0]
    w,u=eigsh(H,k=1,which='SA',tol=1e-11); return w[0],u[:,0]
def run(dims,N,g):
    dd=len(dims); P=np.array(list(itertools.product(*[range(l) for l in dims]))); V=len(P); ix={tuple(p):i for i,p in enumerate(P)}
    bonds=[(i,ix[tuple((P[i]+np.eye(dd,dtype=int)[e])%np.array(dims))]) for i in range(V) for e in range(dd)]
    E=[low(sector(V,k),bonds,g)[0] for k in (N-1,N+1)]; st=sector(V,N); e0,psi=low(st,bonds,g); h=(E[1]-E[0])/2
    conv=E[0]+E[1]-2*e0; bi=np.array([(st>>i)&1 for i in range(V)]); 
    G0=np.zeros(V); ps2=psi*psi
    for j in range(V):    # <S+_0 S-_j>, translation invariance
        if j==0: G0[0]=ps2@bi[0]
        else: k=np.nonzero((bi[0]==0)&(bi[j]==1))[0]; G0[j]=psi[k]@psi[np.searchsorted(st,st[k]^(1|(1<<j)))]
    mom=2*np.pi*P/np.array(dims); a=np.real(np.exp(1j*mom@P.T)@G0); nb=[ix[tuple(np.eye(dd,dtype=int)[e]%np.array(dims))] for e in range(dd)]
    G=np.mean(G0[nb]); zeta=4*np.mean([ps2@((bi[0]-.5)*(bi[j]-.5)) for j in nb]); m=N/V-.5; z=-2*m; Cq=np.mean(np.cos(mom),axis=1); w=np.sum(np.sin(mom)**2,axis=1)
    def slack(a,G,zeta,ash=None):
        M=4*dd*G-2*dd*Cq*zeta-h*z+2*dd*g*(zeta-2*Cq*G); k=w>1e-9; 
        if M[k].min()<=0: return None,None
        x=a if ash is None else ash
        return dd/2*G+np.sum((w*(4*x**3+2*z*x**2)/M)[k])/V-np.sum((w*a*(6*x**2+4*z*x)/M)[k])/V, dd/2*G
    S,ref=slack(a,G,zeta); rnd=min(slack(a,G,zeta,rng.exponential(1,V)**rng.integers(1,4))[0]-S for _ in range(500))
    # control 1: condensate moved to a neighbouring momentum p0 (spiral, a cheap-looking state of the same model)
    p0=2*np.pi/np.array(dims); As=np.real(np.exp(1j*mom@P.T)@(G0*np.cos(P@p0))) ; Gs=np.mean([G0[j]*np.cos(P[j]@p0) for j in nb]); 
    asp=np.array([a[ix[tuple((p-1)%np.array(dims))]] for p in P]); S1,_=slack(asp,Gs,zeta) if Gs>0 else (None,None)
    # control 2: same G and same total number, all occupation put on ONE pair of momenta with large w
    q=np.argsort(-w)[:1]; ac=np.zeros(V); ac[q]=N*1.0; S2,_=slack(ac,G,zeta)
    return dict(V=V,dim=len(st),h=h,conv=conv,a0V=a[0]/V,S=S,ref=ref,rnd=rnd,S1=S1,S2=S2,Gs=Gs)
for dims,N,g in [((8,),4,0.),((12,),4,0.),((12,),6,0.2),((4,4),5,0.),((4,4),8,0.),((4,4),8,.3),((4,4),6,.1),((3,3,3),4,0.),((3,3,3),4,.1)]:
    o=run(dims,N,g); mem()
    ok=o['S']>-1e-9 and o['rnd']>-1e-9 and o['conv']>-1e-9
    say(ok,f"C {dims} N={N} g={g}: dim {o['dim']}, h={o['h']:.3f}, a_0/V={o['a0V']:.3f}; (d/2)G={o['ref']:.4f}, slack at a#=a {o['S']:.4f}, at 500 random a# not smaller")
    say(o['S2'] is not None and o['S2']<0,f"C control: occupation on one momentum with w>0 -> slack {o['S2']}")
    if o['S1'] is not None: print(f"     (spiral with G'={o['Gs']:.3f}: slack {o['S1']:.4f})")
# ---- D. two copies, ring of 5: formula (XJ), bound (m1), measured twist at s->0, with a non-constant window
L=5; I2=np.eye(2); Sp=np.array([[0,1],[0,0]],float); Sz=np.diag([.5,-.5])
def op(o,i,n): 
    r=np.array([[1.]]); 
    for k in range(n): r=np.kron(r,o if k==i else I2)
    return r
sp1=[op(Sp,i,L) for i in range(L)]; sz1=[op(Sz,i,L) for i in range(L)]; Id=np.eye(2**L)
def D(g,N,theta=0.):
    H=sum(-(sp1[x]@sp1[(x+1)%L].T+sp1[(x+1)%L]@sp1[x].T)-2*g*sz1[x]@sz1[(x+1)%L] for x in range(L)); Nz=sum(sz1); n=np.diag(Nz)+L/2
    def e(k): j=np.nonzero(np.abs(n-k)<.1)[0]; w,u=np.linalg.eigh(H[np.ix_(j,j)]); f=np.zeros(2**L); f[j]=u[:,0]; return w[0],f
    h=(e(N+1)[0]-e(N-1)[0])/2; e0,psi=e(N); psi=psi*np.exp(1j*theta*(np.array([sum(x*sz1[x][i,i] for x in range(L)) for i in range(2**L)]))); H=H-h*Nz; E0=e0-h*(N-L/2)
    Psi=np.kron(psi,psi); A=lambda M,v:(M@v.reshape(2**L,2**L)).ravel(); Bc=lambda M,v:(v.reshape(2**L,2**L)@M.T).ravel()
    p=2*np.pi*np.arange(L)/L; ac=lambda M:np.vdot(psi,M@psi)
    G=np.array([[ac(sp1[x]@sp1[y].T) for y in range(L)] for x in range(L)]); F=np.exp(-1j*np.outer(p,np.arange(L)))/np.sqrt(L); a=np.real(np.einsum('px,xy,py->p',F.conj(),G,F)); z=1-2*N/L; c=a+z
    Sm=[sum(F[k,x]*sp1[x].T for x in range(L)) for k in range(L)]
    M=np.array([np.real(ac(S.conj().T@(H@S-S@H)-(H@S-S@H)@S.conj().T)) for S in Sm]); Gn=np.real(np.mean([G[x,(x+1)%L] for x in range(L)]))
    r1=r2=0; lo=9; lo3=9
    for t in range(60):
        v=rng.random(L)**2; Bq=np.exp(rng.uniform(-1.76,1.76,L)); Bq=(Bq+Bq[-np.arange(L)])/2; B=Bq*np.exp(rng.uniform(-1,1)); be=np.sin(p)*B; k=np.array([np.mean(be*np.exp(1j*p*l)) for l in range(L)])
        def X(u): 
            o=0
            for x in range(L):
                Q=sum(k[l]*sp1[(x-l)%L].T for l in range(L)); o=o+v[x]*(A(sp1[x],Bc(Q,u))+A(sp1[x].T,Bc(Q.conj().T,u)))
            return o
        def J(u):
            o=0
            for x in range(L):
                y=(x+1)%L; o=o+v[x]*(-1j*(A(sp1[x],Bc(sp1[y].T,u))-A(sp1[y],Bc(sp1[x].T,u)))+1j*(A(sp1[x].T,Bc(sp1[y],u))-A(sp1[y].T,Bc(sp1[x],u))))
            return o
        K0=lambda u:A(H,u)+Bc(H,u)
        XP=X(Psi); XJ=np.real(np.vdot(XP,J(Psi))); m1=np.real(np.vdot(XP,K0(XP))-np.vdot(Psi,K0(X(XP)))) if theta==0 else np.real(np.vdot(XP,K0(XP))-np.real(np.vdot(K0(Psi),X(XP))))
        Y=np.sum(v*v); vh=np.array([np.sum(v*np.exp(1j*q*np.arange(L))) for q in p]); Ph=np.abs(vh)**2/Y; KK=Ph[(np.arange(L)[:,None]-np.arange(L)[None,:])%L]
        fo=Y/L**2*np.einsum('pq,p,q',KK*(be[:,None]+be[None,:])*(np.sin(p)[:,None]+np.sin(p)[None,:]),a,c); r1=max(r1,abs(fo-XJ))
        mb=Y/L**2*np.einsum('pq,p,q',KK*(be[:,None]**2+be[None,:]**2),c,M); r2=max(r2,m1-mb)
        lo=min(lo,(m1-2*XJ+2*Gn*Y)/Y)
    return r1,r2,lo,Gn,M
for g,N in [(0.,1),(0.,2),(.2,2)]:
    r1,r2,lo,Gn,M=D(g,N); say(r1<1e-10 and r2<1e-9 and lo>-1e-10,f"D ring 5, N={N}, g={g}: formula for Re Omega(XJ_v) error {r1:.1e}; m1-bound {r2:.1e} <= 0; measured twist, 60 random (B,v): smallest value {lo:.4f} >= 0 (2G={2*Gn:.3f}), min M_q {M.min():.3f}")
r1,r2,lo,Gn,M=D(0.,2,2*np.pi/5); say(lo<0,f"D control: spiral state (one turn on the ring) -> smallest value {lo:.4f} < 0, must fail")
print(f"memory {mem():.0f} MB"); print("RESULT "+("OK" if BAD==0 else f"FAIL {BAD}"))
sys.exit(0 if BAD==0 else 1)
