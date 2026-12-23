# tests_spin.py: tests for spin 1 and 3/2 (Section 12.1), and a control without reflection positivity (delta=-1). Floating point.
import numpy as np, itertools
from scipy.optimize import minimize
rng=np.random.default_rng(3)
def spin(S):
    m=np.arange(S,-S-1,-1); Sz=np.diag(m); Sm=np.diag(np.sqrt(S*(S+1)-m[:-1]*m[1:]),-1); return Sz,Sm
def system(Ls,S):
    pts=list(itertools.product(*[range(L) for L in Ls])); ix={p:i for i,p in enumerate(pts)}; B=[]
    for p in pts:
        for a,L in enumerate(Ls): q=list(p); q[a]=(q[a]+1)%L; B.append((ix[p],ix[tuple(q)],a))
    n=len(pts); D=int(2*S+1); Sz,Sm=spin(S); op=lambda M,i:np.kron(np.kron(np.eye(D**i),M),np.eye(D**(n-1-i)))
    return n,B,[op(Sz,i) for i in range(n)],[op(Sm,i) for i in range(n)],[(-1)**sum(p) for p in pts]
for Ls,S in (((4,),1),((2,2),1)):
    n,B,Z,M,sg=system(Ls,S); nb=len(B); hop=[M[x].T@M[y] for x,y,_ in B]; zz=[Z[x]@Z[y] for x,y,_ in B]; stag=sum(a*z for a,z in zip(sg,Z))
    def H(A,lam=0,de=0,eps=None):
        K=sum(np.exp(1j*a)*h for a,h in zip(A,hop)); K=-(K+K.conj().T)+lam*stag+de*sum(zz)
        return K if eps is None else K+2*sum(e*q for e,q in zip(eps,zz))
    out=[]
    for lam,de in ((0,0),(0,-1.)):
        E0=np.linalg.eigvalsh(H(np.zeros(nb),lam,de))[0]
        def need(v):  # constant g needed: E(A,h) at |h| fixed: maximise [E0-lam_min(H-2Re hD)]/|h|^2
            A=v[:nb]; h=v[nb:2*nb]+1j*v[2*nb:]; P=sum(np.conj(h[b])*(M[x]-np.exp(1j*A[b])*M[y]) for b,(x,y,_) in enumerate(B)); return -(E0-np.linalg.eigvalsh(H(A,lam,de)-P-P.conj().T)[0])/np.vdot(h,h).real
        st=(2 if len(Z[0])>200 else 5); best=0
        for t in range(st):
            v=np.concatenate([rng.normal(size=nb)*rng.choice([.05,.5]),rng.normal(size=2*nb)*rng.choice([.3,1.5])]); r=minimize(need,v,method='L-BFGS-B',options=dict(maxiter=6 if len(Z[0])>200 else 25)); best=max(best,-r.fun)
        out.append((lam,de,round(best,3)))
    cmp=[]
    for lam in (0,):
        EH=np.linalg.eigvalsh(H(np.zeros(nb),lam,0,np.ones(nb)))[0]; cmp.append(min(np.linalg.eigvalsh(H(rng.normal(size=nb)*rng.choice([0,.3,2]),lam,0,np.clip(rng.uniform(-1,1.8,nb),-1,1)))[0]-EH for _ in range(40)))
    e0=-np.linalg.eigvalsh(H(np.zeros(nb)))[0]/nb; EH=np.linalg.eigvalsh(H(np.zeros(nb),0,0,np.ones(nb)))[0]
    # hop_b <= s_x+s_y
    s=[S*(S+1)*np.eye(len(Z[0]))-z@z for z in Z]; x,y,_=B[0]; psd=np.linalg.eigvalsh(s[x]+s[y]-hop[0]-hop[0].T)[0]
    print(Ls,'S',S,'needed constant (lam,delta,g<=1 claimed for delta>=0):',out,'| comparison',['%.1e'%c for c in cmp],'| e0 %.4f in [%.3f,%.3f]'%(e0,2*S*S,2*S*S*(1+1/(4*len(Ls)*S))),'| (2/3)E_H-E0 %.3f'%(EH/1.5+e0*nb),'| hop<=s+s %.1e'%psd,flush=True)
print('RESULT tests_spin done')
