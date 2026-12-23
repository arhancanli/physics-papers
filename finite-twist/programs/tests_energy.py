# tests_energy.py: tests by exact diagonalisation (floating point). H_A=-sum(e^{iA}S+_x S-_y+h.c.)
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, sys, time
from scipy.optimize import minimize
rng=np.random.default_rng(5)
def torus(Ls):
    import itertools
    pts=list(itertools.product(*[range(L) for L in Ls])); idx={p:i for i,p in enumerate(pts)}; B=[]
    for p in pts:
        for m,L in enumerate(Ls):
            q=list(p); q[m]=(q[m]+1)%L; B.append((idx[p],idx[tuple(q)],m,p))
    return len(pts),B
def ops(n):
    sm=sp.csr_matrix(np.array([[0,0],[1.,0]])); I=sp.identity
    S=[sp.kron(sp.kron(I(2**i),sm),I(2**(n-1-i)),format='csr') for i in range(n)]
    z=[sp.kron(sp.kron(I(2**i),sp.diags([.5,-.5])),I(2**(n-1-i)),format='csr') for i in range(n)]
    return S,z
def low(H,k=1):
    if H.shape[0]<=600:
        w,v=np.linalg.eigh(H.toarray()); return w[0],v[:,0]
    w,v=sla.eigsh(H,k=k,which='SA',tol=1e-9); i=w.argmin(); return w[i],v[:,i]
class Sys:
    def __init__(s,Ls):
        s.n,s.B=torus(Ls); s.S,s.z=ops(s.n); s.P=[x.T.tocsr() for x in s.S]
        s.hop=[(s.P[x]@s.S[y]).tocsr() for x,y,_,_ in s.B]; s.zz=[(s.z[x]@s.z[y]).tocsr() for x,y,_,_ in s.B]; s.E0=low(s.H(np.zeros(len(s.B))))[0]
    def H(s,A,eps=None):
        M=sum(np.exp(1j*a)*h for a,h in zip(A,s.hop)); M=-(M+M.conj().T)
        if eps is not None: M=M+2*sum(e*q for e,q in zip(eps,s.zz))
        return M.tocsr()
    def Dop(s,b,A,cov=True):
        x,y=s.B[b][:2]; return s.S[x]-(np.exp(1j*A[b]) if cov else 1)*s.S[y]
def gd(sy,starts,cov=True,g=1.0):
    nb=len(sy.B); best=9e9
    def f(v):
        A=v[:nb]; h=v[nb:2*nb]+1j*v[2*nb:]
        K=sum(np.conj(h[b])*sy.Dop(b,A,cov) for b in range(nb)); M=(sy.H(A)-(K+K.conj().T)).tocsr()
        e,u=low(M); val=e+g*np.vdot(h,h).real-sy.E0
        gr=np.zeros(3*nb)
        for b in range(nb):
            x,y=sy.B[b][:2]; hp=np.vdot(u,sy.hop[b]@u); Sy=np.vdot(u,sy.S[y]@u); ph=np.exp(1j*A[b]); Dv=np.vdot(u,sy.Dop(b,A,cov)@u)
            gr[b]=(-2*(1j*ph*hp).real+(2*(np.conj(h[b])*1j*ph*Sy).real if cov else 0))
            gr[nb+b]=-2*Dv.real+2*g*h[b].real; gr[2*nb+b]=-2*Dv.imag+2*g*h[b].imag
        return val,gr
    for t in range(starts):
        v=np.concatenate([rng.uniform(-np.pi,np.pi,nb)*rng.choice([.1,1]),rng.normal(size=2*nb)*rng.choice([.05,.3,1])])
        r=minimize(f,v,jac=True,method='L-BFGS-B',options=dict(maxiter=60)); best=min(best,r.fun)
    return best
def comp(sy,starts,sgn=1.0):
    nb=len(sy.B); EH=low(sy.H(np.zeros(nb),np.ones(nb)))[0]; best=9e9
    for t in range(starts):
        v=np.concatenate([rng.uniform(-np.pi,np.pi,nb)*rng.choice([0,.3,1]),rng.uniform(-1,1,nb)])
        def f(v):
            e,u=low(sy.H(v[:nb],v[nb:])); g=np.zeros(2*nb)
            for b in range(nb): g[b]=-2*(1j*np.exp(1j*v[b])*np.vdot(u,sy.hop[b]@u)).real; g[nb+b]=2*np.vdot(u,sy.zz[b]@u).real
            return e-EH,g
        r=minimize(f,v,jac=True,method='L-BFGS-B',bounds=[(-4,4)]*nb+[(-1,1)]*nb,options=dict(maxiter=60)); best=min(best,r.fun)
    return best,EH/1.5-sy.E0
t0=time.time()
for Ls,st in (((4,),20),((6,),12),((8,),6),((2,2),12),((2,2,2),5),((4,2),5)):
    s=Sys(Ls); print(Ls,'E0/bond',round(s.E0/len(s.B),5),'GD min g=1: %.2e | g=.8: %.3f | noncov: %.3f'%(gd(s,st),gd(s,max(3,st//2),g=.8),gd(s,max(3,st//2),cov=False)),'| comparison min %.2e, (2/3)E_H-E0=%.4f'%comp(s,st),round(time.time()-t0,1),flush=True)
# ferromagnet control for Gaussian domination: H=-sum(hop+2 zz) (isotropic FERRO, not reflection positive)
s=Sys((6,)); nb=len(s.B)
EF=low(s.H(np.zeros(nb),-np.ones(nb)))[0]; bad=9
for t in range(300):
    h=(rng.normal(size=nb)+1j*rng.normal(size=nb))*rng.choice([.02,.1,.3,.6]); A=np.zeros(nb)
    K=sum(np.conj(h[b])*s.Dop(b,A) for b in range(nb)); bad=min(bad,low((s.H(A,-np.ones(nb))-(K+K.conj().T)).tocsr())[0]+np.vdot(h,h).real-EF)
print('FERRO ring 6 E(h)-E(0) min',bad)
# twists
for Ls in ((4,),(6,),(8,),(10,),(12,)):
    s=Sys(Ls); L=Ls[0]; V=s.n; out=[]
    for ph in (np.pi/2,np.pi): 
        A=np.full(len(s.B),ph/L); out.append((low(s.H(A))[0]-s.E0)/(V*(2-2*np.cos(ph/L))))
    print('ring',L,'[E(phi)-E(0)]/(l1 V) at pi/2, pi:',np.round(out,4),flush=True)
s=Sys((4,4)); E1=low(s.H(np.zeros(32),np.ones(32)))[0]
for ph in np.pi*np.arange(1,9)/8:
    A=np.array([ph/4 if m==0 else 0. for _,_,m,_ in s.B]); l1=2-2*np.cos(ph/4)
    print('4x4 phi',round(ph,4),'XY dE %.5f dE/(l1V) %.4f'%((low(s.H(A))[0]-s.E0),(low(s.H(A))[0]-s.E0)/(16*l1)),' Heis AF',(low(s.H(A,np.ones(32)))[0]-E1)/(16*l1),'E0/bond',s.E0/32,flush=True)
# 4x4 random/ascent GD few evaluations
nb=32; bad=9
for t in range(12):
    A=rng.uniform(-1,1,nb)*rng.choice([.1,1]); e,u=low(s.H(A)); h=np.array([rng.choice([.1,.4]) *(rng.normal()+1j*rng.normal()) for b in range(nb)])
    for it in range(4):
        K=sum(np.conj(h[b])*s.Dop(b,A) for b in range(nb)); e,u=low((s.H(A)-(K+K.conj().T)).tocsr()); bad=min(bad,e+np.vdot(h,h).real-s.E0); h=np.array([np.vdot(u,s.Dop(b,A)@u) for b in range(nb)])
print('4x4 GD smallest E(A,h)-E(0)',bad,'time',round(time.time()-t0,1)); print('RESULT tests_energy done')
