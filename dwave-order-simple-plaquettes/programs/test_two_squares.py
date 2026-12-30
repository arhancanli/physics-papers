"""Two squares, two further computations of X and D (floating point, separate codes): second order in the full space of 256 x 256 states of two squares,
and Lanczos energies of the 8-site cluster at two small finite values of t', extrapolated.   usage: test_two_squares.py U1 U2 ..."""
import numpy as np, sys, itertools
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh
n=8; dim=256   # one square: modes 0..3 up, 4..7 down
def cmat(k):
    c=np.zeros((dim,dim))
    for s in range(dim):
        if s>>k&1: c[s^(1<<k),s]=(-1)**bin(s&((1<<k)-1)).count('1')
    return c
C=[cmat(k) for k in range(8)]; Num=np.array([bin(s).count('1') for s in range(dim)]); P=np.diag((-1.)**Num)
UP=np.array([bin(s&15).count('1') for s in range(dim)]); DN=Num-UP
K=np.zeros((dim,dim))
for s in (0,4):
    for i in range(4):
        a=C[s+i].T@C[s+(i+1)%4]; K-=a+a.T
W=np.diag([float(bin((s&15)&(s>>4)).count('1')) for s in range(dim)])
def square(U):
    h=K+U*W; E=np.zeros(dim); Q=np.zeros((dim,dim)); k=0; lab=[]
    for a in range(5):
        for b in range(5):
            ix=np.where((UP==a)&(DN==b))[0]; e,v=np.linalg.eigh(h[np.ix_(ix,ix)])
            for j in range(len(ix)): E[k]=e[j]; Q[ix,k]=v[:,j]; lab.append((a,b)); k+=1
    lab=np.array(lab); N=lab.sum(1)
    i4=min(np.where((lab==(2,2)).all(1))[0],key=lambda q:E[q]); i2=min(np.where((lab==(1,1)).all(1))[0],key=lambda q:E[q])
    mu=(E[i4]-E[i2])/2; Et=E-mu*N; e0=Et[i4]
    oth=np.delete(np.arange(dim),[i4,i2]); return E,Et-e0,Q,i4,i2,mu,(Et[oth]-e0).min(),N
def eff(U,t):
    E,Et,Q,i4,i2,mu,gap,N=square(U); st={4:Q[:,i4],2:Q[:,i2]}
    den=Et[:,None]+Et[None,:]
    def psi(al,be):
        M=np.zeros((dim,dim))
        for i in range(4):
            for j in range(4):
                if t[i][j]:
                    for s in (0,4):
                        c,d=C[s+i],C[s+j]
                        M-=t[i][j]*(np.outer(c.T@(P@st[al]),d@st[be])+np.outer(P@(c@st[al]),d.T@st[be]))
        return Q.T@M@Q
    p={k:psi(*k) for k in ((4,4),(2,2),(4,2),(2,4))}
    def r(a,b):
        num=p[a]*p[b]; bad=(abs(den)<1e-9)&(abs(num)>1e-18); assert not bad.any()
        return -np.where(abs(num)>1e-26,num/np.where(abs(den)<1e-9,1,den),0).sum()
    return dict(e44=r((4,4),(4,4)),e22=r((2,2),(2,2)),e42=r((4,2),(4,2)),e24=r((2,4),(2,4)),X=r((4,2),(2,4)),g=gap,mu=mu)
def D_of(d): return (d['e44']+d['e22']-d['e24']-d['e42'])/(2*abs(d['X']))
par=[[float(i==j) for j in range(4)] for i in range(4)]
edge=np.zeros((4,4)); edge[1,0]=edge[2,3]=1       # x direction of the plane: bonds 1-0', 2-3'
# --- path 2: 8 sites, own bit code: spin-up string first, sites 0..3 square R, 4..7 square R'
def cluster(U,tp,t,nu,nd):
    bonds=[(i,(i+1)%4,1.) for i in range(4)]+[(4+i,4+(i+1)%4,1.) for i in range(4)]+[(i,4+j,tp*t[i][j]) for i in range(4) for j in range(4) if t[i][j]]
    def one(m):
        B=[s for s in range(256) if bin(s).count('1')==m]; ix={s:q for q,s in enumerate(B)}; T=np.zeros((len(B),len(B)))
        for s in B:
            for a,b,x in bonds:
                for p,q in ((a,b),(b,a)):           # c*_p c_q
                    if s>>q&1 and not s>>p&1:
                        lo,hi=min(p,q),max(p,q); between=bin(s>>(lo+1)&((1<<(hi-lo-1))-1)).count('1')
                        T[ix[s^(1<<p)^(1<<q)],ix[s]]-=x*(-1)**between
        return B,T
    Bu,Tu=one(nu); Bd,Td=one(nd)
    from scipy.sparse import kron,identity,diags,csr_matrix
    dd=np.array([bin(a&b).count('1') for a in Bu for b in Bd],float)
    return (kron(csr_matrix(Tu),identity(len(Bd)))+kron(identity(len(Bu)),csr_matrix(Td))+diags(U*dd)).tocsr()
def low(H,k):
    rng=np.random.default_rng(1); w=eigsh(H,k=k,which='SA',ncv=80,tol=1e-15,maxiter=20000,v0=rng.normal(size=H.shape[0]),return_eigenvectors=False); return np.sort(w)
def finite(U,t,tp):
    E=square(U); e4,e2=E[0][E[3]],E[0][E[4]]
    a=low(cluster(U,tp,t,4,4),1)[0]-2*e4; b=low(cluster(U,tp,t,2,2),1)[0]-2*e2; w=low(cluster(U,tp,t,3,3),2)-e4-e2
    return np.array([a+b-w[0]-w[1],(w[1]-w[0])/2])/tp**2      # V, |X|
if __name__=='__main__':
    bad=0
    for U in map(float,sys.argv[1:]):
        for nm,t in (('parallel',par),('plane',edge)):
            d=eff(U,t); sc=np.sqrt(d['g']/abs(d['X'])); q=[finite(U,t,f*sc) for f in (.06,.03)]; r=(4*q[1]-q[0])/3; D=r[0]/2/r[1]; bad+=abs(D-D_of(d))>5e-5 or abs(r[1]/abs(d['X'])-1)>1e-3
            print(f"U={U:<5} {nm:9s} t'={.06*sc:.2e},{.03*sc:.2e} D={q[0][0]/2/q[0][1]:.6f},{q[1][0]/2/q[1][1]:.6f} -> D={D:.6f} |X|={r[1]:.4f}  (second order: {D_of(d):.6f}, {abs(d['X']):.4f})",flush=True)
    assert not bad; print('RESULT TWO SQUARES OK')
