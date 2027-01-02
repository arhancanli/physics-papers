# Exact diagonalisation from the statement alone. Host = star of M levels E_i with weights e_i (spectral measure nu).
# A: comparison with the frozen spin; B: twisted traces with a packet; C: host without levels near the Fermi energy.
import numpy as np, resource
rng=np.random.default_rng(20270102)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def fermi(n):
    a=np.array([[0,1],[0,0]],float); Z=np.diag([1.,-1.]); I=np.eye(2); out=[]
    for k in range(n):
        m=np.eye(1)
        for i in range(n): m=np.kron(m, Z if i<k else a if i==k else I)
        out.append(m)
    return out
Sz=np.diag([.5,-.5]); Sp=np.array([[0,1],[0,0]],float); Sm=Sp.T
class Sys:
    def __init__(s,M):
        s.M=M; c=fermi(2*M); D=4**M
        s.c=[[np.kron(np.eye(2),c[2*i+k]) for k in (0,1)] for i in range(M)]      # k=0 up, 1 down
        s.Sz,s.Sp,s.Sm=[np.kron(x,np.eye(D)) for x in (Sz,Sp,Sm)]
        s.nd=[[np.diag(s.c[i][k].T@s.c[i][k]) for k in (0,1)] for i in range(M)]
        s.stot=np.diag(s.Sz)+.5*sum(s.nd[i][0]-s.nd[i][1] for i in range(M)); s.num=sum(s.nd[i][0]+s.nd[i][1] for i in range(M))
    def V(s,J,eu,ed,eu2=None,ed2=None):            # creators with eu,ed ; annihilators with eu2,ed2
        eu2=eu if eu2 is None else eu2; ed2=ed if ed2 is None else ed2
        cu=sum(eu2[i]*s.c[i][0] for i in range(s.M)); cd=sum(ed2[i]*s.c[i][1] for i in range(s.M))
        Cu=sum(eu[i]*s.c[i][0].T for i in range(s.M)); Cd=sum(ed[i]*s.c[i][1].T for i in range(s.M))
        return J/2*(s.Sz@(Cu@cu-Cd@cd)+s.Sp@Cd@cu+s.Sm@Cu@cd)
    def one(s,hu,hd):
        return sum(hu[i,j]*s.c[i][0].T@s.c[j][0]+hd[i,j]*s.c[i][1].T@s.c[j][1] for i in range(s.M) for j in range(s.M) if hu[i,j] or hd[i,j])
def lse(x): m=x.max(); return m+np.log(np.exp(x-m).sum())
def ldet(h,b): return np.logaddexp(0,-b*np.linalg.eigvalsh(h)).sum()
def sectors(S,H):
    key=np.round(2*S.stot).astype(int)*100+np.round(S.num).astype(int); E=[];m=[]
    for k in np.unique(key):
        I=np.where(key==k)[0]; w=np.linalg.eigvalsh(H[np.ix_(I,I)]); E+=list(w); m+=[S.stot[I[0]]]*len(I)
    return np.array(E),np.array(m)
def theta(S,E,e,J,b,h,Jb):
    H=S.one(np.diag(E),np.diag(E))+S.V(J,e,e); En,m=sectors(S,H); h0=np.diag(E); P=np.outer(e,e)
    free=lambda x:sum(ldet(h0-k*x/2*np.eye(S.M),b) for k in (1,-1))
    Th=(lse(-b*En+b*h*m)-lse(-b*En)-free(h)+free(0))/b
    fr=lambda x:sum(ldet(h0+k*Jb/4*P-k*x/2*np.eye(S.M),b) for k in (1,-1))
    return Th,h/2+(fr(h)-fr(0)-free(h)+free(0))/b
def partA():
    worst=-9;n=0
    for M in (2,3,4):
        S=Sys(M)
        for q in range({2:60,3:60,4:14}[M]):
            E=rng.uniform(-2,2,M)+rng.uniform(-1,1); e=rng.normal(size=M); e/=np.linalg.norm(e)
            J=rng.choice([-1,1])*rng.uniform(.1,7); b=rng.uniform(.5,25); h=rng.uniform(.01,2)
            t,nn=theta(S,E,e,J,b,h,J); worst=max(worst,t-nn); n+=1
    bad=0;k=0
    S=Sys(3)
    for q in range(40):
        E=rng.uniform(-2,2,3); e=rng.normal(size=3); e/=np.linalg.norm(e); J=-rng.uniform(1,6); b=rng.uniform(4,20); h=rng.uniform(.01,.5)
        t,nn=theta(S,E,e,J,b,h,-J); bad=max(bad,t-nn); k+=t>nn+1e-9
    print(f"A comparison with the frozen spin: {n} random hosts of 2 to 4 levels, both signs of J, max(Theta - N) = {worst:.2e} (must be <= 0)")
    print(f"A control, ferromagnetic system against the bound of |J|: violated in {k} of 40, worst {bad:.3f} (must be > 0)")
    return worst<1e-10 and bad>.01
def expm_h(H,x): w,U=np.linalg.eigh(H); return (U*np.exp(-x*w))@U.T
def partB():
    # chain sites 0,1,2 with a packet plus one level of the rest turned rigidly with the spin: M=4
    S=Sys(4); ok=True; rmax=0; idm=0; vb=-9; ctrl=0
    for q in range(3):                                            # q=2: nearly free spin, strong rotation (here the control must fail)
        f=np.array([1,.5*rng.uniform(-1,1),.25*rng.uniform(-1,1),.6]); f/=np.linalg.norm(f)
        J=rng.uniform(.5,4) if q<2 else .05; b=rng.uniform(6,12); h1=np.zeros((4,4)); h1[0,1]=h1[1,0]=h1[1,2]=h1[2,1]=1.; h1[3,3]=rng.choice([-1,1])*rng.uniform(1,2)
        V=S.V(J,f,f); H=S.one(h1,h1)+V; w,U=np.linalg.eigh(H); w=w-w[0]; lz=np.log(np.exp(-b*w).sum()); E0=np.linalg.eigvalsh(H)[0]
        tau=b/2; sp=U.T@S.Sp@U; sm=U.T@S.Sm@U
        lhs=abs(np.einsum('i,ij,j,ji->',np.exp(-(b-tau)*w),sp,np.exp(-tau*w),sm))/np.exp(lz)
        a=rng.uniform(.4,1.6) if q<2 else 1.6; R=b/4
        prof=lambda r:a*np.log(R/np.clip(r,.3,R))
        def F(t):
            d0=min(abs(t),abs(t-b)); d1=abs(t-tau); j=np.array([0,1,2,0.])
            return prof(np.hypot(d0,j/2))-prof(np.hypot(d1,j/2))
        n=64; ts=(np.arange(n)+.5)*b/n; I=0; ep=1e-5
        for t in ts:
            Ft=F(t); dF=(F(t+ep)-F(t-ep))/(2*ep)
            W=Ft[0]*np.diag(S.Sz)+sum(.5*Ft[i]*(S.nd[i][0]-S.nd[i][1]) for i in range(4))
            X=np.exp(W)[:,None]*H*np.exp(-W)[None,:]; A=(X+X.T)/2
            dW=dF[0]*np.diag(S.Sz)+sum(.5*dF[i]*(S.nd[i][0]-S.nd[i][1]) for i in range(4)); A=A-np.diag(dW)
            phi=(Ft[0]-Ft)/2; ep_,em_=np.exp(phi)*f,np.exp(-phi)*f
            cu,cd=[lambda v,k=k:sum(v[i]*S.c[i][k] for i in range(4)) for k in (0,1)]
            Vt=J/2*(S.Sz@(cu(em_).T@cu(ep_)-cd(ep_).T@cd(em_))+S.Sp@cd(ep_).T@cu(ep_)+S.Sm@cu(em_).T@cd(em_))
            y=np.cosh(np.diff(Ft[:3])/2); hy=h1.copy()
            for i in (0,1): hy[i,i+1]=hy[i+1,i]=y[i]
            A2=S.one(hy,hy)-np.diag(dW)+(Vt+Vt.T)/2; idm=max(idm,abs(A-A2).max())
            e_t=max(np.linalg.norm(ep_-f),np.linalg.norm(em_-f)); vb=max(vb,np.linalg.norm(Vt-V,2)-1.5*J*(2*e_t+e_t*e_t))
            I+=(lse(-b*(np.linalg.eigvalsh(A)-E0))-lz)/b*(b/n)
        gain=np.exp(-F(0)[0]+F(tau)[0]); rhs=gain*np.exp(I); rmax=max(rmax,lhs/rhs); ctrl=max(ctrl,lhs/gain)
    print(f"B twisted traces, packet and one far level, 3 systems: largest (left side)/(bound) = {rmax:.3f} (must be <= 1); generator: difference {idm:.1e}; |V_t-V| minus its bound <= {vb:.1e}")
    print(f"B control, bound without the free energy: ratio {ctrl:.2f} (must be > 1)")
    return rmax<=1 and idm<1e-9 and vb<1e-9 and ctrl>1
def chiloc(S,E,e,J,bs):
    H=S.one(np.diag(E),np.diag(E))+S.V(J,e,e); w,U=np.linalg.eigh(H); w-=w[0]; s=(U.T@S.Sz@U)**2; r=[]
    for b in bs:
        p=np.exp(-b*w); d=w[:,None]-w[None,:]; near=abs(d)<1e-9
        with np.errstate(divide='ignore',invalid='ignore'): k=np.where(near,b*(p[:,None]+p[None,:])/2,(p[None,:]-p[:,None])/np.where(near,1,d))
        r.append((s*k).sum()/p.sum())
    return r
def partC():
    S=Sys(4); e=np.ones(4)/2; bs=(5,20,80,320)
    for J in (.5,-.5):
        r=chiloc(S,np.array([-1.5,-1,1,1.5]),e,J,bs); print(f"C control, host without levels within 1 of the Fermi energy, J={J}: T chi_loc =",' '.join(f"{x/b:.4f}" for x,b in zip(r,bs)),"(must not fall)")
        ok=r[-1]/bs[-1]>.15
    return ok
r=[partA(),partB(),partC()]
print("ALL PASS" if all(r) else "FAIL",[bool(x) for x in r],f"peak {peak():.0f} MB"); raise SystemExit(0 if all(r) else 1)
