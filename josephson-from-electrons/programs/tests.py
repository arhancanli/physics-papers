"""Tests in floating point on systems of 4 to 8 sites (exact diagonalisation) and controls that must fail. They are not part of the proof and say nothing about large L.
usage: python3 tests.py      (about two minutes, below 200 MB; numpy and scipy)"""
import sys, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
ok=True; controls=0
def check(name,c,info=''):
    global ok; ok&=bool(c); print(('passed: ' if c else 'FAILED: ')+name+(' | '+info if info else ''),flush=True)
def control(name,c,info=''):
    global ok,controls; ok&=bool(c); controls+=bool(c); print(('refused as it must be: ' if c else 'CONTROL FAILED: ')+name+(' | '+info if info else ''),flush=True)
low=lambda M: np.linalg.eigvalsh((M+M.conj().T).toarray()/2)[0] if M.shape[0]<450 else sla.eigsh(M,k=1,which='SA',return_eigenvectors=False,tol=1e-11,ncv=30)[0]
# ---------------------------------------------------------------- graphs: bonds (x,y,weight,is it a contact?)
def loop(n2,g):                                 # four layers of n2 = 1 or 2 sites, vertical bonds 1,g,1,g
    b=[(2*k,2*k+1,1.,0) for k in range(4)] if n2==2 else []
    return 4*n2,b+[(n2*k+j,(n2*(k+1)+j)%(4*n2),(1.,g)[k%2],k%2) for k in range(4) for j in range(n2)]
# ---------------------------------------------------------------- electrons
def configs(n,N): B=[s for s in range(2**n) if bin(s).count('1')==N]; return B,{s:i for i,s in enumerate(B)}
def hopping(n,N,b,tau,A):                       # one spin: -tau_b (e^{iA_b/2} c*_x c_y + h.c.)
    B,ix=configs(n,N); r,c,v=[],[],[]
    for (x,y,w,k),a in zip(b,A):
        lo,hi=min(x,y),max(x,y); mask=((1<<hi)-1)^((1<<(lo+1))-1); t=-tau*np.sqrt(w)*np.exp(.5j*a)
        for j,s in enumerate(B):
            if (s>>y)&1 and not (s>>x)&1:
                i=ix[s^(1<<x)^(1<<y)]; z=t*(-1)**bin(s&mask).count('1'); r+=[i,j]; c+=[j,i]; v+=[z,np.conj(z)]
    return sp.csr_matrix((v,(r,c)),shape=(len(B),)*2,dtype=complex),B
def electrons(n,b,A,tau,Nu,Nd):                 # hopping, list of states, number of singles
    Ku,Bu=hopping(n,Nu,b,tau,A); Kd,Bd=hopping(n,Nd,b,tau,A); K=(sp.kron(Ku,sp.identity(len(Bd)))+sp.kron(sp.identity(len(Bu)),Kd)).tocsr()
    st=[(s,t) for s in Bu for t in Bd]; return K,st,np.array([bin(s^t).count('1') for s,t in st])
def split(K,sing):
    C=K.tocoo(); d=sing[C.row]-sing[C.col]; return [sp.csr_matrix((C.data[d==k],(C.row[d==k],C.col[d==k])),shape=K.shape) for k in (0,2,-2)]
def diagonal(st,n,b,U,V):
    m=np.array([[((s>>i)&1)+((t>>i)&1)-1. for i in range(n)] for s,t in st]); d=-U*np.array([bin(s&t).count('1') for s,t in st],float)
    for x,y,w,k in b:
        if not k: d-=V*m[:,x]*m[:,y]
    return d
def E_el(n,b,phi,u,U=1.,V=0.,N=None):
    A=[phi/2 if k else 0. for *_,k in b]; N=N or n//2; K,st,sg=electrons(n,b,A,u,N,N); return low(K+sp.diags(diagonal(st,n,b,U,V)))
# ---------------------------------------------------------------- pairs = spins 1/2
def spins(n):
    sm=np.array([[0,0],[1,0]],complex); out=[]
    for i in range(n):
        M=np.eye(1)
        for j in range(n): M=np.kron(M,sm if i==j else np.eye(2))
        out.append(sp.csr_matrix(M))
    return out
Sm=spins(8); Sp=[s.conj().T.tocsr() for s in Sm]; S3=[(p@m-m@p)/2 for p,m in zip(Sp,Sm)]; ONE=sp.identity(256,format='csr'); half=np.array([bin(i).count('1')==4 for i in range(256)])
def h_pairs(b,A,ds,h=None,dw=2.):
    H=sp.csr_matrix((256,256),dtype=complex)
    for i,(x,y,w,k) in enumerate(b):
        e=np.exp(1j*A[i]); H=H-w*(e*Sp[x]@Sm[y]+np.conj(e)*Sp[y]@Sm[x])+w*(dw if k else ds)*S3[x]@S3[y]
        if h is not None: D=Sm[x]-e*Sm[y]; H=H-w*(np.conj(h[i])*D+h[i]*D.conj().T-abs(h[i])**2*ONE)
    return H.toarray()
def e_pairs(n,b,phi,ds):                         # half filling; n=4 is embedded in 8 sites with a second, uncoupled copy
    A=[phi/2 if k else 0. for *_,k in b]
    if n==8: return np.linalg.eigvalsh(h_pairs(b,A,ds)[np.ix_(half,half)])[0]
    P=np.array([bin(i&15).count('1')==2 and (i>>4)==0 for i in range(256)]); return np.linalg.eigvalsh(h_pairs([(x+4,y+4,w,k) for x,y,w,k in b],A,ds)[np.ix_(P,P)])[0]
# 1. electrons against pairs (Corollary 4.4)
rng=np.random.default_rng(7); lo,hi=9e9,-9e9; per=[]
for n2 in (1,2):
    for g in (.09,.3):
        n,b=loop(n2,g); W=sum(w for _,_,w,_ in b); 
        for v in (1.,.6):
            for u in (1/20,1/40):
                J=2*u*u; E=[]
                for phi in (0,np.pi/2,np.pi,2*np.pi):
                    e=E_el(n,b,phi,u,1.,v*u*u); E.append(e); r=(e+n/2+J*W/2-J*e_pairs(n,b,phi,2*(1-v)))/(J*u*u*n); lo,hi=min(lo,r),max(hi,r)
                per.append(abs(E[3]-E[0])/(J*u*u*n))
check('Corollary 4.4 on 4 and 8 sites, u = 1/20 and 1/40',-4250<=lo and hi<=650,'error between %.2f and %.2f u^2 J per site (allowed -4250 to 650)'%(lo,hi))
check('Theorem 3.2(i)',max(per)<=4900,'|E(2pi)-E(0)| <= %.2f u^2 J per site (allowed 4900)'%max(per))
# 2. Lemma 4.1
def zeta(u,xi=.175): m=.5-1.75*xi-36*u-72*u*u*(1/xi-1); return 72*u*u/m+144*u*u*(1/xi-1)
graphs=[('ring of 4',)+loop(1,.3),('star of 5',5,[(0,i,1.,0) for i in range(1,5)]),('chain of 5',5,[(i,i+1,1.,0) for i in range(4)])]
def lemma41(n,b,u,z):
    w=9.; A=rng.uniform(-3,3,len(b))
    for Nu in range(n+1):
        for Nd in range(Nu+1):
            K,st,sg=electrons(n,b,A,u,Nu,Nd); X=K+sp.diags(sg/2.)
            for q,a in zip(b,A): Kp=split(electrons(n,[q],[a],u,Nu,Nd)[0],sg)[1]; X=X+(Kp.conj().T@Kp)/(1-z)
            w=min(w,low(X.tocsr()))
    return w
m=min(lemma41(n,b,1e-3,zeta(1e-3)) for _,n,b in graphs); check('Lemma 4.1 at u = 1/1000, all sectors, three graphs',m>-1e-13,'lowest eigenvalue %.0e'%m)
m=min(lemma41(n,b,.02,0.) for _,n,b in graphs); control('Lemma 4.1 with zeta = 0',m<-1e-9,'lowest eigenvalue %.1e = %.1f u^4 U'%(m,m/.02**4))
# 3. Lemma 4.3: the trial state on 8 sites
for g in (.09,.3):
    n,b=loop(2,g); u=.04; J=2*u*u; V=.6*u*u; A=[0.]*len(b); K,st,sg=electrons(n,b,A,u,4,4); dg=diagonal(st,n,b,1.,V); HU=diagonal(st,n,b,1.,0.); nb=[{y for x,y,*_ in b if x==i}|{x for x,y,*_ in b if y==i} for i in range(n)]
    Kp=[split(electrons(n,[q],[0.],u,4,4)[0],sg)[1] for q in b]; P=np.nonzero(sg==0)[0]; Hp=(-sum(k.conj().T@k for k in Kp)).tocsr()[P][:,P].toarray()+np.diag((dg-HU)[P]); e,w=np.linalg.eigh(Hp); Om=np.zeros(len(st),complex); Om[P]=w[:,0]
    good=lambda q,M: all(not({q[0],q[1]}&({b[i][0],b[i][1]}|nb[b[i][0]]|nb[b[i][1]])) for i in M)
    psi={():Om}; stack=[()]
    while stack:
        M=stack.pop()
        for k,q in enumerate(b):
            if (not M or k>M[-1]) and good(q,M): psi[M+(k,)]=-(Kp[k]@psi[M]); stack.append(M+(k,))
    T=sum(psi.values()); Z=np.vdot(T,T).real; mean=sum(len(M)*np.vdot(x,x).real for M,x in psi.items())/Z
    d1=abs(np.vdot(T,(K+sp.diags(HU))@T).real/Z+n/2+mean); d2=(np.vdot(T,(K+sp.diags(dg))@T).real/Z+n/2-e[0])/(J*u*u*n)
    check('Lemma 4.3, g=%.2f, %d good sets'%(g,len(psi)),d1<1e-12 and d2<=650,'identity (4.5) to %.0e, energy %.1f u^2 J per site (allowed 650)'%(d1,d2))
# 4. Lemmas 5.1 and 5.2 ; the torus with two in-plane sites has every in-plane bond twice
for g,ds in ((.1,0.),(.3,1.)):
    n,b=loop(2,g); b=b+[q for q in b if not q[3] and q[1]==q[0]+1 and q[0]%2==0]; A0=[0.]*len(b); e0=np.linalg.eigvalsh(h_pairs(b,A0,ds))[0]; m=9.
    for t in range(20):
        A=rng.uniform(-3,3,len(b))*(t%3>0); h=(rng.normal(size=len(b))+1j*rng.normal(size=len(b)))*(.05,.2,.6)[t%3 if t<17 else 0]
        m=min(m,np.linalg.eigvalsh(h_pairs(b,A,ds,h))[0]-e0)
    check('Lemma 5.1, g=%.1f, delta=%.0f, 20 random fields'%(g,ds),m>-1e-10,'smallest excess %.3f'%m); m=9.
    for th in (0,.8,np.pi/2):
        e,w=np.linalg.eigh(h_pairs(b,[th if k else 0. for *_,k in b],ds)); p=w[:,0]; Z=sum(q[2]*(2. if q[3] else ds)*np.vdot(p,S3[q[0]]@(S3[q[1]]@p)).real for q in b); m=min(m,Z-(ds/4*(e[0]-Z)-g*n*(.25+ds/8+ds/(2-ds))))
    check('Lemma 5.2, same parameters, 3 phases',m>-1e-10,'smallest slack %.2f'%m)
def ratio(ws):                                   # largest eigenvalue of Lap^(1/2) chi Lap^(1/2) on a ring: domination would give <= 1
    n=len(ws); b=[(i,(i+1)%n,w,0) for i,w in enumerate(ws)]; H=h_pairs(b,[0.]*n,0.)[:2**8:,:]; Lap=np.zeros((n,n))
    for x,y,w,_ in b: Lap[x,x]+=w; Lap[y,y]+=w; Lap[x,y]-=w; Lap[y,x]-=w
    # the sites n,...,7 are free: project them on "down"
    P=np.array([(i&(2**(8-n)-1))==2**(8-n)-1 for i in range(256)]); H=H[np.ix_(P,P)].real; e,w=np.linalg.eigh(H); X=np.zeros((n,n)); d=e-e[0]; inv=np.where(d>1e-9,1/np.where(d>1e-9,d,1),0)
    for S in (Sm,Sp): B=np.array([w.T@(s[P][:,P].toarray().real@w[:,0]) for s in S[:n]]); X+=(B*inv)@B.T
    l,q=np.linalg.eigh(Lap); q=q[:,l>1e-9]*np.sqrt(l[l>1e-9]); return np.linalg.eigvalsh(q.T@X@q)[-1]
r2,r3=ratio((1,.1,1,.1)),ratio((1,1,.1,1,1,.1)); check('films of two layers on a ring of 4',r2<=1,'ratio %.3f <= 1'%r2); control('Lemma 5.1 for films of THREE layers (ring of 6)',r3>1,'ratio %.3f > 1'%r3)
# 5. the averages (5.5), (5.6) on 4 sites with a random matrix D
N=4; pauli=[np.array(m,complex)/2 for m in ([[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]])]
def emb(m,i):
    M=np.eye(1)
    for j in range(N): M=np.kron(M,m if j==i else np.eye(2))
    return M
X=[[emb(m,i) for i in range(N)] for m in pauli]; c=rng.normal(size=(4,4)); D=c@c.T; sub=np.array([0,1,0,1]); D[sub[:,None]!=sub[None,:]]=0; D=D/np.sqrt(np.outer(np.diag(D),np.diag(D)))*.9; Di=np.linalg.inv(D); o=np.exp(-.9/8)
def av(a,O,pol=()):
    V=np.eye(1)
    for _ in range(N): V=np.kron(V,np.linalg.eigh(pauli[a])[1])
    sg=np.array([[((k>>(N-1-i))&1)-.5 for i in range(N)] for k in range(2**N)]); d=sg[:,None]-sg[None]; mu=(sg[:,None]+sg[None])/2; f=np.exp(-np.einsum('abi,ij,abj->ab',d,D,d)/8)
    if len(pol)==1: f=f*mu[:,:,pol[0]]
    if len(pol)==2: f=f*(mu[:,:,pol[0]]*mu[:,:,pol[1]]+Di[pol[0],pol[1]])
    return V@((V.conj().T@O@V)*f)@V.conj().T
one=np.eye(2**N,dtype=complex); err=0
for x in range(N):
    for y in range(N):
        W=0; WW=0; Sy=X[0][y]-1j*X[1][y]
        for f,s in ((0,1),(1,0)):
            for a in (0,1): W=W+(1,1j)[a]/2*av(f,av(s,Sy,(x,) if a==s else ()),(x,) if a==f else ())
            for a in (0,1):
                for a2 in (0,1):
                    pf=tuple([x]*(a==f)+[y]*(a2==f)); ps=tuple([x]*(a==s)+[y]*(a2==s)); WW=WW+(1,1j)[a]*(1,-1j)[a2]/2*av(f,av(s,one,ps),pf)
        G=(X[0][x]+1j*X[1][x])@Sy if x!=y else one/2; Gs=X[0][x]@X[0][y]+X[1][x]@X[1][y]; Pm=(np.cosh(D[x,y]/4)-1)*Gs+2*np.sinh(D[x,y]/4)*X[2][x]@X[2][y]
        e1=W-(o+o*o)/2*G-o*o/2*Pm; e2=WW-o*G-(1-o)**2/2*Gs-o*o/2*Pm-2*Di[x,y]*one
        if x==y: e1=e1+e1.conj().T; e2=e2+e2.conj().T
        err=max(err,abs(e1).max(),abs(e2).max())
check('averages of the measurement',err<1e-12,'largest error %.0e'%err)
# 6. controls of the physics: the period h/2e with a minimum at zero is a sign of pairs
k=2*np.pi*np.arange(400)/400; ek=(-2*np.cos(k)[:,None]-2*np.cos(k)[None]).ravel()
def free(phi,g=.1): return sum(2*np.minimum(ek+s*abs(1+np.sqrt(g)*np.exp(1j*(phi/4+q))),0).sum() for q in (0,np.pi) for s in (1,-1))/400**2
f=[free(p)-free(0) for p in (np.pi,2*np.pi,4*np.pi)]; control('period h/2e for free electrons (U = V = 0, L = 400, g = 0.1)',f[1]<-1e-2,'(E(phi)-E(0))/(tau L^2) = %.5f, %.5f, %.5f at phi = pi, 2pi, 4pi: also proportional to the area, but period h/e and highest at zero flux'%tuple(f))
n,b=loop(2,.09); att,rep=[],[]
for u in (1/20,1/40):
    J=2*u*u*.09
    for l,U,V in ((att,1.,u*u),(rep,-1.,0.)): E=[E_el(n,b,p,u,U,V) for p in (0,np.pi)]; l.append((E[1]-E[0])/J)
control('a coupling of order tau_w^2/U for repulsion (U -> -U)',rep[0]<0 and rep[1]<0 and abs(rep[1])<.4*abs(rep[0]) and att[1]>.1,'(E(pi)-E(0))/(gJ) at u = 1/20, 1/40: repulsion %.4f, %.4f (falls like u^2); attraction %.4f, %.4f (stays)'%(*rep,*att))
print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); print('TESTS PASSED, %d controls refused'%controls if ok and controls==4 else 'TESTS FAILED'); sys.exit(0 if ok else 1)
