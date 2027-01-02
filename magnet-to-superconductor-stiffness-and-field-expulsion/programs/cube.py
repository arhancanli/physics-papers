# The torus 2 x 2 x 2 (eight units, every neighbour twice), T = 0, sector of the state s...s (even numbers of 1, 2, 3; no net charge).
# Twists and random static fields. Floating point; a small system proves nothing about large L.
from five import *
rng=np.random.default_rng(4); N=8; W=6**np.arange(N)
idx=np.arange(6**N,dtype=np.int32); ok=np.ones(6**N,bool); dig=np.empty((6**N,N),np.int8)
for j in range(N): dig[:,j]=(idx//W[j])%6
for a in (1,2,3): ok&=((dig==a).sum(1)%2==0)
ok&=((dig==4).sum(1)==(dig==5).sum(1)); st=idx[ok]; dig=dig[ok]; pos=np.full(6**N,-1,np.int32); pos[st]=np.arange(len(st)); dim=len(st); print("dimension",dim)
pairs=[(x,x|(1<<j),j) for j in range(3) for x in range(8) if not x>>j&1]
# moves on (x,y): |ss>->|aa>, |sa>->|as>; pair terms: factor e^{iA} for |+ s><s +|, |s -><- s|, |+ -><s s|, |s s><- +|   (4 = +, 5 = -)
def moves(x,y):
    dx,dy=dig[:,x],dig[:,y]; spin=[];pair=[]
    for a in (1,2,3):
        for (p,q,u,v) in ((0,0,a,a),(a,a,0,0),(0,a,a,0),(a,0,0,a)):
            m=np.nonzero((dx==p)&(dy==q))[0]; spin.append((pos[st[m]+(u-p)*W[x]+(v-q)*W[y]],m.astype(np.int32)))
    for (p,q,u,v) in ((0,4,4,0),(5,0,0,5),(0,0,4,5),(5,4,0,0)):
        m=np.nonzero((dx==p)&(dy==q))[0]; pair.append((pos[st[m]+(u-p)*W[x]+(v-q)*W[y]],m.astype(np.int32)))
    return [(np.concatenate([t[0] for t in z]),np.concatenate([t[1] for t in z])) for z in (spin,pair)]
Ms=[moves(x,y) for x,y,_ in pairs]; del idx,ok
SP=sum(sp.csr_matrix((np.ones(len(s[0])),s),shape=(dim,dim)) for s,_ in Ms)
PP=[sp.csr_matrix((np.ones(len(p[0]),np.float32),p),shape=(dim,dim)) for _,p in Ms]; PT=[p.T.tocsr() for p in PP]; del Ms
from scipy.sparse.linalg import LinearOperator
def E0(vc,vs,amp,v0=None):
    def mv(v):
        v=v.ravel(); r=-2*vs*(SP@v)
        for k in range(12): r=r-vc*(amp[k]*(PP[k]@v)+np.conj(amp[k])*(PT[k]@v))
        return r
    e,v=eigsh(LinearOperator((dim,dim),matvec=mv,dtype=complex),k=1,which="SA",tol=1e-7,ncv=12,v0=v0); return e[0],v[:,0]
amps=lambda A:np.array([np.exp(1j*A[k][0])+np.exp(-1j*A[k][1]) for k in range(12)])   # bonds x->y (phase A) and y->x (phase A')
twist=lambda t:[(t/2,t/2) if j==0 else (0,0) for _,_,j in pairs]
for vc,vs in ((1,.5),(1,.9),(.9,1),(.5,1)):
    f0,v=E0(vc,vs,amps(twist(0))); d=[E0(vc,vs,amps(twist(t)),v)[0]-f0 for t in (1.,np.pi)]; p2=E0(vc,vs,amps(twist(2*np.pi)),v)[0]-f0
    rf=[E0(vc,vs,amps(rng.uniform(-np.pi,np.pi,(12,2))),v)[0]-f0 for _ in range(2)]; M=max(vc,vs)
    print("V_c=%.1f V_s=%.1f  E(twist)-E(0) at 1 and pi: %.4f %.4f   two random fields: %.3f %.3f"%(vc,vs,*d,*rf))
    check("  no field lowers the energy; period 2 pi",min(d+rf)>0 and abs(p2)<1e-4)
    if vc<vs: check("  twist below 18 V_s L^2 q^L",d[1]<18*4*vc**2,"%.4f < %.2f"%(d[1],72*vc**2))
    else: check("  twist at most .5401 V_c theta^2 L",d[0]<=.5401*2,"%.4f"%d[0])
finish()
