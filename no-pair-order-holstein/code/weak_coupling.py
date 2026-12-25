# Numbers of Section 12 in ordinary floating point; NOT proofs. Static energy E(sigma) = sum (sigma+mu)^2/2U - Tr|sigma - t|, square lattice, kappa = 1.
import numpy as np
def torus(Lx,Ly):
    N=Lx*Ly; t=np.zeros((N,N))
    for x in range(Lx):
        for y in range(Ly):
            for a,b in ((1,0),(0,1)): i,j=x*Ly+y,((x+a)%Lx)*Ly+(y+b)%Ly; t[i,j]+=.25; t[j,i]+=.25
    return t
# 1 mu = -(kappa-U): the constant field sigma = kappa has no gap. Is there a static field with lower energy? 10 x 10 torus, 9 starts, relaxation
rng=np.random.default_rng(3); L=10; N=L*L; t=torus(L,L); X,Y=[v.ravel() for v in np.meshgrid(range(L),range(L),indexing='ij')]; par=(-1.)**(X+Y)
def en(s,U,mu): w=np.linalg.eigvalsh(np.diag(s)-t); return ((s+mu)**2).sum()/(2*U)-np.abs(w).sum(),np.abs(w).min()
def relax(s,U,mu):
    for k in range(250):
        w,v=np.linalg.eigh(np.diag(s)-t); new=U*((v*v)*np.sign(w)).sum(1)-mu; d=np.abs(new-s).max(); s=.4*s+.6*new
        if d<1e-7: break
    return s
for U in (.3,.5,.6,.7,.75,.8,.85,.9,.95):
    mu=U-1; e0,g0=en(np.ones(N),U,mu)
    st={"checkerboard":par,"full":-np.ones(N),"one pair":np.where(np.arange(N)==55,-1,1),"stripes":np.where((X+Y)%4<2,1,-1),"one pair per four sites":np.where((X%2==0)&(Y%2==0),-1,1),"disc":np.where((X-5)**2+(Y-5)**2<7,par,1)}
    for k in range(3): st["random %d"%k]=rng.choice([-1,1],N,p=[.2+.1*k,.8-.1*k])
    o=[]
    for n,p in st.items(): s=relax(U*p-mu,U,mu); e,g=en(s,U,mu); o.append(((e-e0)/N,n,g,s.max()-s.min()))
    o.sort(); e,n,g,v=o[0]
    print("1 U=%.2f kappa, mu=%.2f: lowest energy per site minus that of sigma=kappa: %.5f; gap %.3f; %s"%(U,mu,e,g,"field constant" if v<1e-3 else "pattern (start: %s)"%n))
# 2 repair of single sites: all other levels |sigma| >= kappa, one bad level; smallest best gain found by a search over surroundings and mu
rng=np.random.default_rng(5); t=torus(4,4); N=16
def Eb(S,U,mu): M=-np.broadcast_to(t,(len(S),N,N)).copy(); i=np.arange(N); M[:,i,i]+=S; return ((S+mu)**2).sum(1)/(2*U)-np.abs(np.linalg.eigvalsh(M)).sum(1)
for U in (1.5,1.4,1.35,1.3,1.25,1.2):
    lv=np.r_[1,1.01,1.03,np.linspace(1.06,1.6*U,16)]; lv=np.r_[lv,-lv]; best=9
    def f(s,mu): S=np.repeat(s[None],len(lv)+1,0); S[1:,0]=lv; e=Eb(S,U,mu); return e[0]-e[1:].min()
    def fix(q): q[1:]=np.where(np.abs(q[1:])<1,np.where(q[1:]>=0,1.,-1.),q[1:]); q[0]=np.clip(q[0],-.999,.999); return q
    for start in range(10):
        s=fix(rng.choice([-1,1],N)*rng.uniform(1,1.5,N)); s[0]=rng.uniform(-1,1); mu=rng.uniform(-.25,.25); c=f(s,mu); st=.5
        for it in range(2000):
            q=s+st*rng.normal(size=N)*(rng.random(N)<.3)
            if rng.random()<.2: k=rng.integers(N); q[k]=-q[k]
            q=fix(q); m=mu+.2*st*rng.normal(); v=f(q,m)
            if v<c: s,mu,c=q,m,v
            else: st=max(st*.996,.0015)
        best=min(best,c)
    print("2 U=%.2f kappa, 4 x 4 torus: smallest gain found by the repair of one site: %.4f kappa"%(U,best),flush=True)
print("RESULT weak_coupling: ended (floating point, no proof)")
