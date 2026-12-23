# Second set: model B, own program (kron of one-species matrices, restricted to one S^z sector). Ring of 4 (all of Fock space) and the 2x2x2 torus
# (d = 3, every neighbour pair joined by TWO bonds with independent phases, 24 bonds).
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, resource
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
rng=np.random.default_rng(11)
class Lat:
    def __init__(s,Ls,torsign=True):
        s.pts=list(itertools.product(*[range(l) for l in Ls])); ix={p:i for i,p in enumerate(s.pts)}; s.n=len(s.pts); s.b=[]; s.s=[]; s.mu=[]
        for p in s.pts:
            for m in range(len(Ls)):
                r=list(p); r[m]=(p[m]+1)%Ls[m]; sg=(-1)**sum(p[:m])*((-1)**(Ls[m]//2-1) if p[m]==Ls[m]-1 else 1)
                s.b.append((ix[p],ix[tuple(r)])); s.s.append(sg if torsign else 1); s.mu.append((p,m))
        s.s=np.array(s.s); n=s.n; N=2**n; pc=np.array([bin(i).count("1") for i in range(N)])
        occ=(np.arange(N)[:,None]>>np.arange(n))&1
        def ann(x):
            st=np.arange(N)[occ[:,x]==1]; sg=(-1.)**(np.array([bin(i&((1<<x)-1)).count("1") for i in st])); return sp.csr_matrix((sg,(st^(1<<x),st)),(N,N))
        s.c=[ann(x) for x in range(n)]; s.par=sp.diags((-1.)**pc); s.pc=pc; s.occ=occ; s.N=N
    def sector(s,dz):   # basis (up,dn) with N_up-N_dn = dz; dz=None: all
        U,D=np.meshgrid(np.arange(s.N),np.arange(s.N),indexing="ij"); k=(s.pc[U]-s.pc[D]==dz) if dz is not None else np.ones_like(U,bool)
        ids=(U*s.N+D)[k]; one=sp.identity(s.N,format="csr"); R=lambda M: M.tocsr()[ids][:,ids]
        s.hop=[]; s.pair=[]
        for x,y in s.b:
            K=(s.c[x].T@s.c[y]).tocsr(); s.hop.append(R(sp.kron(K,one))+R(sp.kron(one,K))); s.pair.append(R(sp.kron(K,K)))
        s.bx=[R(sp.kron(s.par@s.c[x],s.c[x])) for x in range(s.n)]      # c_dn c_up = (P c) (x) c
        u=s.occ[ids//s.N].astype(float); d=s.occ[ids%s.N].astype(float); s.q=(u-d)**2; s.nn=u+d; s.dim=len(ids)
        s.ons=-((u-.5)*(d-.5)).sum(1); s.vv=sum((s.nn[:,x]-1)*(s.nn[:,y]-1) for x,y in s.b); return s
    def H(s,t,J,U,V,a,h=None,wrong=False):
        M=sp.diags(U*s.ons+V*s.vv).astype(complex).tocsr()
        for i,(x,y) in enumerate(s.b):
            O=-t*s.s[i]*np.exp(1j*a[i])*s.hop[i]-J*np.exp(2j*a[i])*s.pair[i]
            if h is not None:
                ph=np.exp((-2j if wrong else 2j)*a[i]); O=O-J*np.conj(h[i])*(s.bx[x]-ph*s.bx[y])
            M=M+O+O.conj().T
        return M+(sp.identity(s.dim)*J*np.sum(abs(h)**2) if h is not None else 0*sp.identity(s.dim))
def low(M):
    if M.shape[0]<=300: w,v=np.linalg.eigh(M.toarray()); return w[0],v[:,0]
    w,v=sl.eigsh(M,k=1,which="SA",tol=1e-9,ncv=24); return w[0],v[:,0]
ex=lambda O,v: np.vdot(v,O@v)
def flux(L,Ls,k):  # one-plane-type flux 2 pi k (pair) spread evenly over the planes orthogonal to direction 3 (or the (0,1) planes)
    a=np.zeros(len(L.b)); B=2*np.pi*k/(Ls[0]*Ls[1])
    for i,(p,m) in enumerate(L.mu):
        if m==1: a[i]=B*p[0]/2
        if m==0 and p[0]==Ls[0]-1: a[i]=-B*Ls[0]*p[1]/2
    return a
def lap(L,A):
    D=np.zeros((L.n,L.n),complex)
    for i,(x,y) in enumerate(L.b): D[x,x]+=1; D[y,y]+=1; D[x,y]-=np.exp(1j*A[i]); D[y,x]-=np.exp(-1j*A[i])
    return D
def test(name,Ls,dz,sets,ntry,niter):
    L=Lat(Ls).sector(dz); C=Lat(Ls,False).sector(dz); d=len(Ls); E0c={}
    print(f"== {name}: dimension {L.dim}, bonds {len(L.b)}",flush=True)
    for (t,J,U,V) in sets:
        z=np.zeros(len(L.b)); E0,_=low(L.H(t,J,U,V,z)); E0c,_=low(C.H(t,J,U,V,z)); mn=[];mc=[];mw=[];rat=0;umax=0;ea=[]
        for m in range(ntry):
            a=[flux(L,Ls,2) if d>1 else z*0+.4, rng.uniform(-np.pi,np.pi,len(z)), rng.normal(size=len(z))*.3][m%3]
            h=(rng.normal(size=len(z))+1j*rng.normal(size=len(z)))*.4
            for it in range(niter):         # adversary: h -> <D_b> lowers the left side in every step
                w,v=low(L.H(t,J,U,V,a,h)); mn.append(w-E0); b=[ex(L.bx[x],v) for x in range(L.n)]; h=np.array([b[x]-np.exp(2j*a[i])*b[y] for i,(x,y) in enumerate(L.b)])
            w,v=low(L.H(t,J,U,V,a)); ea.append(w-E0); u=(abs(v)**2)@L.q; tau=2*(2*d)**.5*abs(t); umax=max(umax,u.max())
            if t and U: rat=max(rat,(u/(1-u)).max()**.5/(4*tau/U))
            if m<3:
                hh=(rng.normal(size=len(z))+1j*rng.normal(size=len(z)))*.7
                mc.append(low(C.H(t,J,U,V,a))[0]-E0c); mw.append(low(L.H(t,J,U,V,a,hh,True))[0]-E0)
        api=flux(L,Ls,2*Ls[0]*Ls[1]//2) if d>1 else z+np.pi/len(z)   # electron flux pi per square
        print(f" t,J,U,V={t,J,U,V}: GD min(lhs-E0)={min(mn):.4g} ({len(mn)} cases); E(A)-E0 min {min(ea):.4g}; one quantum pair h/2e: {ea[0]:.4g}; u_x max {umax:.3g}, ratio to bound {rat:.3g} |"
              f" electron flux pi: with s {low(L.H(t,J,U,V,api))[0]-E0:.4g}, CONTROL all signs +: {low(C.H(t,J,U,V,api))[0]-E0c:.4g}; CONTROL wrong phase in D_b: {min(mw):.4g}",flush=True)
    return L
if __name__=="__main__":
    L=test("ring of 4, whole Fock space",(4,),None,[(1,.5,2,.3),(1,0,4,0),(.1,1,20,0)],9,6)
    # t = 0: boson problem; unpaired sites are vacancies and cost at least U/2 each
    J,U=1.,.7; a=rng.uniform(-np.pi,np.pi,4); M=L.H(0,J,U,0,a); bad=0; lowS={}
    for S in itertools.product((0,1),repeat=4):
        i=np.where((L.q==np.array(S)).all(1))[0]; lowS[S]=np.linalg.eigvalsh(M[i][:,i].toarray())[0]
    xy=np.zeros((16,16),complex)
    for i,(x,y) in enumerate(L.b):
        for st in range(16):
            if st>>y&1 and not st>>x&1: k=st^(1<<x)^(1<<y); xy[k,st]-=np.exp(2j*a[i]); xy[st,k]-=np.exp(-2j*a[i])
    e=np.linalg.eigvalsh(xy)[0]; print(f"t=0: E(empty S)+UV/4-J*boson energy = {lowS[(0,0,0,0)]+U-J*e:.2e}; min over S of E_S-E_0-(U/2)|S| = {min(v-lowS[(0,)*4]-U/2*sum(S) for S,v in lowS.items()):.2e}")
    test("2x2x2 torus, S^z=0",(2,2,2),0,[(1,.3,4,0),(.1,1,20,0),(1,.05,8,.1)],3,3)
    test("2x2x2 torus, S^z=1/2",(2,2,2),1,[(1,.3,4,0)],2,2)
    print("RESULT done MB",mem())
