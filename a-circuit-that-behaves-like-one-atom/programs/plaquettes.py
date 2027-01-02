# Exact diagonalisation (floating point) of islands WITH a magnetic term: one square, 4 vertices, 4 bonds, 1 face, in the sector u=1, spins M/2. Own code.
# E = E_long(N_1..N_4) + r(1,1,1,1); hop: N_v+1, N_{v+1}-1, r+1/4; face term -(1/2g^2) d^2/dr^2; field energy g^2/2 (|E_long|^2+4r^2): oscillator of frequency 2 in r.
import numpy as np, itertools, sys
from scipy.linalg import expm
from scipy.sparse import coo_matrix, kron, identity, diags
from scipy.sparse.linalg import eigsh
def island(M,N,t,g2,nh=12,k=16,charge=True):
    cf=[c for c in itertools.product(range(M+1),repeat=4) if sum(c)==N]; ix={c:i for i,c in enumerate(cf)}; n=len(cf); el=np.zeros(n)
    for i,c in enumerate(cf):
        e=np.cumsum(np.array(c)-N/4); e=e-e.mean(); el[i]=(e**2).sum()*g2/2
    r=[];s=[];v=[]
    for i,c in enumerate(cf):
        for b in range(4):
            x,y=b,(b+1)%4
            if c[x]<M and c[y]>0:
                d=list(c); d[x]+=1; d[y]-=1; r.append(ix[tuple(d)]); s.append(i); v.append(((c[x]+1)*(M-c[x])*c[y]*(M-c[y]+1))**.5)
    Up=coo_matrix((v,(r,s)),shape=(n,n)).tocsr()
    if charge:
        a=np.diag(np.sqrt(np.arange(1,61)),1); S=expm(-(g2**.5/4)*(a-a.T))[:nh,:nh]                    # shift r -> r+1/4
        H=kron(diags(el),identity(nh))+kron(identity(n),diags(2*(np.arange(nh)+.5)))-t*(kron(Up,S)+kron(Up.T,S.T))
    else: nh=1; H=-t*(Up+Up.T)
    k=min(k,n*nh-2); w,V=eigsh(H.tocsr(),k=k,which='SA',v0=np.ones(n*nh)); o=np.argsort(w); return dict(M=M,cf=cf,ix=ix,nh=nh,H=H.tocsr(),w=w[o],V=V[:,o])
def raisepair(a,b2,b):                                                       # B_b from island N to island N+2: two electrons arrive at the ends of bond b, r unchanged
    M=a['M']; x,y=b,(b+1)%4; r=[];s=[];v=[]
    for i,c in enumerate(a['cf']):
        if c[x]<M and c[y]<M: d=list(c); d[x]+=1; d[y]+=1; r.append(b2['ix'][tuple(d)]); s.append(i); v.append(((c[x]+1)*(M-c[x])*(c[y]+1)*(M-c[y]))**.5/M**2)
    return kron(coo_matrix((v,(r,s)),shape=(len(b2['cf']),len(a['cf']))),identity(a['nh'])).tocsr()
def order(a,c):                                                              # exact loss and its bound (cost up + cost down)/gap
    B=raisepair(a,c,0); p,q=a['V'][:,0],c['V'][:,0]; u=B@p; d=B.T@q; up=u@(c['H']@u)/(u@u)-a['w'][0]; dn=d@(a['H']@d)/(d@d)-c['w'][0]; gap=c['w'][1]-c['w'][0]
    return (q@u)**2/(u@u),1-(up+dn)/gap,gap,(q@u)**2
def levels(isl,N0,nm,EC4,ng,EJ,single=False,keep=9,num=4):
    ns=range(-nm,nm+1); A={n:isl[N0+2*n] for n in ns}; Bt={n:isl[N0-2*n] for n in ns}; T={}
    for n in ns:
        if n==nm: continue
        t=0
        for b in ([0] if single else range(4)):
            up=A[n+1]['V'][:,:keep].T@(raisepair(A[n],A[n+1],b)@A[n]['V'][:,:keep]); dn=Bt[n+1]['V'][:,:keep].T@(raisepair(Bt[n+1],Bt[n],b).T@Bt[n]['V'][:,:keep]); t=t+np.kron(up,dn)
        T[n]=t/(1 if single else 4)
    wL=T[0][0,0]; K=keep**2; D=(2*nm+1)*K; H=np.zeros((D,D)); J=np.zeros((2*nm+1,)*2); e0=A[0]['w'][0]+Bt[0]['w'][0]; rem=0
    for i,n in enumerate(ns):
        g=A[n]['w'][0]+Bt[n]['w'][0]; e=(A[n]['w'][:keep,None]+Bt[n]['w'][None,:keep]).ravel()-g+EC4*(n-ng)**2; H[i*K:(i+1)*K,i*K:(i+1)*K]=np.diag(e); J[i,i]=EC4*(n-ng)**2
        if n<nm:
            H[(i+1)*K:(i+2)*K,i*K:(i+1)*K]=-EJ/2/wL*T[n]; H[i*K:(i+1)*K,(i+1)*K:(i+2)*K]=-EJ/2/wL*T[n].T; J[i,i+1]=J[i+1,i]=-EJ/2*T[n][0,0]/wL
            if n==0: rem=(T[n][1:,0]**2).sum()/wL**2
    return np.linalg.eigvalsh(H)[:num],np.linalg.eigvalsh(J)[:num],wL,rem
import resource
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform=='darwin' else 1024)
    if m>280: sys.exit('STOP: %d MB'%m)
    return m
bad=0
print('ORDER: exact part |<Psi\',B Psi>|^2/|B Psi|^2 and its lower bound 1-(cost up + cost down)/gap (must be <= exact)')
for M,N,t,g2,name in ((10,20,.25,2.,'charged'),(10,16,.25,2.,'charged'),(8,16,.35,2.,'charged'),(4,8,1.,1.,'FEW ORBITALS, bound empty'),(4,8,.02,4.,'INSULATOR, bound empty'),(3,8,.01,6.,'INSULATOR, bound empty')):
    a=island(M,N,t,g2,k=3); c=island(M,N+2,t,g2,k=3); ex,bd,gap,m=order(a,c); a2=island(M,N,t,g2,nh=13,k=3); c2=island(M,N+2,t,g2,nh=13,k=3); ex2=order(a2,c2)[0]
    print(f'  M={M} N={N} t={t} g^2={g2} {name}: gap {gap:.3f}, exact {ex:.4f} (larger basis {ex2:.4f}), bound {bd:.4f}, element^2 {m:.4f}'); bad+=bd>ex+1e-9 or ('empty' in name)!=(bd<0) or abs(ex-ex2)>1e-4; peak(); del a2,c2
M,N0,t,g2=4,8,1.,1.; isl={N:island(M,N,t,g2) for N in range(N0-6,N0+7,2)}; gap=min(i['w'][1]-i['w'][0] for i in isl.values())
print(f'LEVELS of two squares, M=4, N_0=8, island gap {gap:.3f}, 4E_C=.2, the islands\' own ground energies absorbed')
for ng,EJ,single,nm_ in ((0.,.3,False,'averaged contact'),(.5,.3,False,'averaged contact'),(.25,.6,False,'averaged contact'),(0.,.3,True,'contact at one bond'),(0.,6.,False,'E_J LARGER THAN THE GAP')):
    x,y,w,rem=levels(isl,N0,3,.2,ng,EJ,single); x2=levels(isl,N0,3,.2,ng,EJ,single,keep=12)[0]; err=np.abs(x-y).max()
    print(f'  n_g={ng} E_J={EJ} {nm_}: exact {np.round(x,4)} pendulum {np.round(y,4)} largest error/E_J {err/EJ:.4f}, |remainder|^2/w^2 {rem:.4f}, keep 9 -> 12 changes {np.abs(x-x2).max():.1e}')
    bad+=(err/EJ>.1)!=(EJ>1)
print('IDENTITIES of Section 6 for random graded matrices'); rng=np.random.default_rng(5); d=7; H=[(lambda q:q+q.T)(rng.normal(size=(d,d))) for _ in range(4)]; W=[rng.normal(size=(d,d)) for _ in range(3)]
f=[np.linalg.eigh(h) for h in H]; E=[q[0][0] for q in f]; P=[q[1][:,0] for q in f]; n=1
p,pp=P[n],P[n+1]; w=pp@W[n]@p; mu=E[n+1]-E[n]; chi=W[n]@p-w*pp; chs=W[n].T@pp-w*p; C=[H[i+1]@W[i]-W[i]@H[i] for i in range(3)]
Q=W[n].T@W[n]; Qs=W[n]@W[n].T; S=W[n].T@C[n]+C[n].T@W[n]; Ss=W[n]@C[n].T+C[n]@W[n].T; q=p@Q@p; qs=pp@Qs@pp; s=p@S@p; ss=pp@Ss@pp
xi=Q@p-q*p; xis=Qs@pp-qs*pp; sg=S@p-s*p; sgs=Ss@pp-ss*pp; h0=H[n]-E[n]*np.eye(d); h1=H[n+1]-E[n+1]*np.eye(d); a=(W[n]@p)@h1@(W[n]@p); as_=(W[n].T@pp)@h0@(W[n].T@pp)
d11=a+as_-(s-ss)/2-mu*(qs-q); d12=(q-qs)*w-xis@chi+chs@xi; rhs=mu*w*(qs-q)+xis@h1@chi+mu*(xis@chi)-mu*(chs@xi)+chs@h0@xi-chs@sg+sgs@chi; d13=(s-ss)*w-rhs
u,dw=W[n]@p,W[n-1].T@p; am=dw@(H[n-1]-E[n-1]*np.eye(d))@dw; dc=p@(W[n].T@C[n]-C[n-1]@W[n-1].T)@p; d14=a+am-dc+mu*(u@u)-(E[n]-E[n-1])*(dw@dw)
print('  defects %.1e %.1e %.1e %.1e; CONTROL, last term of the third identity left out: %.1e'%(abs(d11),abs(d12),abs(d13),abs(d14),abs(d13+sgs@chi))); bad+=max(map(abs,(d11,d12,d13,d14)))>1e-10 or abs(sgs@chi)<1e-6
print('peak %d MB'%peak()); print('ALL AS EXPECTED' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
