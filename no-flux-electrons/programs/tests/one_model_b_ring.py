# Ring part of the kill tests (60 MB). The 4x2 part is one_model_b_flux.py (separate program, sectors of fixed numbers, 70 MB). 
# Kill tests, electrons with one site per lattice point: H_a = -t sum s_b(e^{ia}c*c+h.c.) - J sum(e^{2ia}b*_x b_y+h.c.) - U sum(n-1/2)(n-1/2) + V sum(n_x-1)(n_y-1)
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource
rng=np.random.default_rng(5)
def fock(n):
    Z=sp.diags([1.,-1.]).tocsr(); a=sp.csr_matrix([[0,1.],[0,0]]); I=sp.identity(2,format='csr'); ops=[]
    for m in range(2*n):
        o=sp.identity(1,format='csr')
        for k in range(2*n): o=sp.kron(o,Z if k<m else a if k==m else I,format='csr')
        ops.append(o)
    return [(ops[2*x],ops[2*x+1]) for x in range(n)]
def lattice(L1,L2,flux=True):
    idx=lambda x,y:(x%L1)*L2+y%L2; b=[]
    for x in range(L1):
        for y in range(L2):
            b.append((idx(x,y),idx(x+1,y),(-1)**(L1//2-1) if x==L1-1 and flux else 1))
            if L2>1: b.append((idx(x,y),idx(x,y+1),((-1)**x if flux else 1)*((-1)**(L2//2-1) if y==L2-1 and flux else 1)))
    return b
class Mod:
    def __init__(s,L1,L2):
        s.n=L1*L2; s.c=fock(s.n); s.b=[d@u for u,d in s.c]; s.N=[(u.T@u,d.T@d) for u,d in s.c]; s.L=(L1,L2); s.id=sp.identity(4**s.n,format='csr')
        P=np.array(sum(u+d for u,d in s.N).diagonal()); s.even=np.where(P%2==0)[0]; s.odd=np.where(P%2==1)[0]
    def H(s,a,t,J,U,V,flux=True,h=None,mult=1.):
        H=sp.csr_matrix((4**s.n,)*2,dtype=complex)
        for x in range(s.n): H=H-U*(s.N[x][0]-.5*s.id)@(s.N[x][1]-.5*s.id)
        for k,(x,y,sg) in enumerate(lattice(*s.L,flux)):
            for q in (0,1):
                T=s.c[x][q].T@s.c[y][q]*np.exp(1j*a[k])*(-t*sg); H=H+T+T.conj().T
            B=s.b[x].T@s.b[y]*np.exp(2j*a[k])*(-J); H=H+B+B.conj().T
            H=H+V*(s.N[x][0]+s.N[x][1]-s.id)@(s.N[y][0]+s.N[y][1]-s.id)
            if h is not None:
                D=(s.b[x]-np.exp(2j*a[k])*s.b[y])*np.conj(h[k]); H=H-J*(D+D.conj().T)+J*mult*abs(h[k])**2*s.id
        return H
    def e(s,H,parity='both',vec=False):
        r=[]
        for S in ((s.even,s.odd) if parity=='both' else (s.even,)):
            h=H[S][:,S]
            r.append(np.linalg.eigvalsh(h.toarray())[0] if len(S)<=600 else sl.eigsh(h,k=1,which='SA',tol=1e-10)[0][0])
        return min(r)
m=Mod(4,1); worst=9; bad=0; badcontrol=0; need=0
for it in range(400):
    t,J,U,V=rng.uniform(0,2),rng.uniform(.05,2),rng.uniform(-3,6),rng.uniform(0,1); z=np.zeros(4)
    e0=m.e(m.H(z,t,J,U,V)); a=rng.uniform(0,2*np.pi,4)*rng.choice([.05,1]); h=(rng.normal(size=4)+1j*rng.normal(size=4))*rng.choice([.1,.4,1])
    g=m.e(m.H(a,t,J,U,V,h=h))-e0; worst=min(worst,g); bad+=g<-1e-9
    badcontrol+=(m.e(m.H(a,t,J,U,V,flux=False,h=h))-m.e(m.H(z,t,J,U,V,flux=False)))<-1e-9
print(f"ring 4, 400 random (t,J,U,V,a,h): Gaussian domination min(lhs-E(0))={worst:.3e}, violations {bad}; control without the reference sign: violations {badcontrol}",flush=True)
# local bound on unpaired sites
bad=0;rat=0
for it in range(200):
    t,J,U,V=rng.uniform(.05,1),rng.uniform(0,2),rng.uniform(1,20),rng.uniform(0,1); H=m.H(rng.uniform(0,6.3,4),t,J,U,V)
    r=[]
    for S in (m.even,m.odd):
        w,v=np.linalg.eigh(H[S][:,S].toarray()); r.append((w[0],v[:,0],S))
    w,v,S=min(r,key=lambda q:q[0]); f=np.zeros(256,complex); f[S]=v
    for x in range(4):
        u=np.vdot(f,((m.N[x][0]-m.N[x][1])@(m.N[x][0]-m.N[x][1]))@f).real; tau=2*np.sqrt(2)*t
        rat=max(rat,np.sqrt(u/(1-u))/(4*tau/U)); bad+=np.sqrt(u/(1-u))>4*tau/U+1e-9
print(f"ring 4: local bound sqrt(u/(1-u)) <= 4 tau/U: violations {bad}, largest ratio {rat:.3f}",flush=True)
print("RESULT done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
