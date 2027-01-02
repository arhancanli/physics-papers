# Common parts. One unit = two electron sites c, d = 16 states; the five operators n_1..n_5 and D = n_4 - i n_5.
# unit16(even): explicit electrons (occupation numbers, signs of Jordan and Wigner); even=True multiplies every n_a by P on both sides (version E).
# unit7(): version E in the basis s,1,2,3,+,-,dead; the dead state stands for the 10 states on which all n_a vanish.
import numpy as np, scipy.sparse as sp, resource, sys
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3)
BAD=[]
def check(name,ok,val="",control=False):
    print(("PASS " if ok else "FAIL ")+("control " if control else "")+name+("  "+val if val else ""),flush=True)
    if not ok: BAD.append(name)
    if peak()>280: print("FAIL memory"); sys.exit(1)
def finish():
    print("peak MB %.0f"%peak()); print("FAILED" if BAD else "ALL OK"); sys.exit(1 if BAD else 0)
def unit16(even=False):
    a=np.array([[0,1],[0,0]],float); z=np.diag([1.,-1]); I=np.eye(2)
    def mode(j):
        m=np.eye(1)
        for k in range(4): m=np.kron(m,a if k==j else (z if k<j else I))
        return m
    cu,cd,du,dd=[mode(j) for j in range(4)]; T=lambda m:m.T
    Sp=lambda u,d:T(u)@d
    def S(u,d): return (Sp(u,d)+T(Sp(u,d)))/2+0j,(Sp(u,d)-T(Sp(u,d)))/2j,(T(u)@u-T(d)@d)/2+0j
    Sc,Sd=S(cu,cd),S(du,dd); Ds=T(cu)@T(dd)-T(cd)@T(du)
    n=[Sc[i]-Sd[i] for i in range(3)]+[(Ds+Ds.T)/2+0j,(Ds-Ds.T)/2j]
    Nc=T(cu)@cu+T(cd)@cd; Nd=T(du)@du+T(dd)@dd
    if even:
        P=np.diag((np.diag(Nc+Nd)%2==0).astype(float)); n=[P@m@P for m in n]
    return n,np.diag(Nc-Nd)**2,np.diag(Nc+Nd)
def unit7():
    n=[]
    for i in (1,2,3):
        m=np.zeros((7,7),complex); m[0,i]=m[i,0]=1; n.append(m)
    D=np.zeros((7,7),complex); D[5,0]=D[0,4]=2**.5      # D = n4 - i n5 removes a pair
    n+=[(D+D.conj().T)/2,(D.conj().T-D)/2j]; return n
def emb(m,x,N):
    k=m.shape[0]; return sp.kron(sp.kron(sp.identity(k**x),sp.csr_matrix(m)),sp.identity(k**(N-1-x)),format="csr")
class Sys:
    """N units; bonds = list of (x,y,V,A,xi), V = (V1..V5), A = phase felt by a pair on (x,y), xi = complex source"""
    def __init__(s,n,N,diag=None):
        s.n,s.N,s.k=n,N,n[0].shape[0]; s.e=[[emb(m,x,N) for m in n] for x in range(N)]
        s.D=[s.e[x][3]-1j*s.e[x][4] for x in range(N)]; s.dim=s.k**N
        s.diag=sum(emb(np.diag(diag).astype(complex),x,N) for x in range(N)) if diag is not None else sp.csr_matrix((s.dim,s.dim),dtype=complex)
    def H(s,bonds):
        H=s.diag.copy()
        for x,y,V,A,xi in bonds:
            for i in range(3):
                if V[i]: H=H-V[i]*(s.e[x][i]@s.e[y][i])
            Dy=np.exp(1j*A)*s.D[y]; n4=(Dy+Dy.conj().T)/2; n5=(Dy.conj().T-Dy)/2j
            H=H-V[3]*(s.e[x][3]@n4)-V[4]*(s.e[x][4]@n5)
            if xi:
                d=s.D[x]-Dy; H=H+.5*V[3]*(-(np.conj(xi)*d+xi*d.conj().T)+abs(xi)**2*sp.identity(s.dim))
        H=H.tocsr(); H.data[abs(H.data)<1e-14]=0; H.eliminate_zeros(); return H
    def F(s,bonds,T):
        H=s.H(bonds); nc,lab=connected_components(H,directed=False); ev=[]
        order=np.argsort(lab,kind="stable"); cut=np.searchsorted(lab[order],np.arange(nc+1))
        for c in range(nc):
            ix=order[cut[c]:cut[c+1]]
            if len(ix)<=1500: ev.append(np.linalg.eigvalsh(H[ix][:,ix].toarray())[:None if T else 1])
            else: ev.append(eigsh(H[ix][:,ix],k=1,which="SA",tol=1e-10)[0])
        ev=np.concatenate(ev); m=ev.min(); return m if T==0 else m-T*np.log(np.exp(-(ev-m)/T).sum())
def dead(T,W=0.): return np.array([0]*6+[-T*np.log(8*np.exp(-W/T)+2*np.exp(-4*W/T)) if T else 1e3])
