"""Exact ground states of hard-core bosons, H = -sum(b*b+h.c.) + 2D sum n n, D = V/2t. Test of the theorem on momenta next to Q = (pi,pi,pi)
(w, convexity, sum rule, bound) and of the losses LG/rho^2 of two particles on a large torus. Double precision."""
import numpy as np, itertools, resource, sys, scipy.sparse as sp, scipy.sparse.linalg as sl
bad=0
def system(dims):
    V=int(np.prod(dims)); co=np.array(list(np.ndindex(*dims))); ix=lambda r:int(np.ravel_multi_index(tuple(np.mod(r,dims)),dims)); E=np.eye(len(dims),dtype=int)
    return V,co,ix,[[(x,ix(co[x]+e)) for x in range(V)] for e in E]          # a side of length 2 has double bonds
def basis(V,N):
    s=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(V),N)],dtype=np.int64); return np.sort(s)
def ham(V,N,bonds,D):
    s=basis(V,N); n=len(s); R=[];C=[];W=[]; d=np.zeros(n)
    for x,y in bonds:
        a=(s>>x)&1; b=(s>>y)&1; d+=2*D*(a&b); m=np.nonzero(a^b)[0]; R.append(m); C.append(np.searchsorted(s,s[m]^((1<<x)|(1<<y)))); W.append(-np.ones(len(m)))
    return s,sp.csr_matrix((np.concatenate(W),(np.concatenate(R),np.concatenate(C))),(n,n))+sp.diags(d)
def ground(V,N,bonds,D):
    s,H=ham(V,N,bonds,D); 
    if len(s)<30: w,v=np.linalg.eigh(H.toarray()); return s,w[0],np.abs(v[:,0])
    w,v=sl.eigsh(H,1,which='SA',tol=1e-13,v0=np.ones(len(s))); v=v[:,0]*np.sign(v[:,0].sum()); return s,w[0],v
def test(dims,N,D):
    V,co,ix,bd=system(dims); d=len(dims); allb=[b for e in bd for b in e]; rho=N/V; global bad
    s,E,f=ground(V,N,allb,D); s1,E1,_=ground(V,N-1,allb,D); _,E2,_=ground(V,N+1,allb,D); w=2*d-(E-E1); w0=2*d*(1-2*rho); n1=len(s1)
    B=np.zeros((V,n1)); 
    for x in range(V):
        m=np.nonzero((s>>x)&1)[0]; B[x,np.searchsorted(s1,s[m]^(1<<x))]=f[m]                 # b_x f
    occ=np.array([(s1>>x)&1 for x in range(V)])
    q=np.mean([(f**2*((s>>x)&1)*((s>>y)&1)).sum() for x,y in allb]); sC=0; worst=0; worst0=0; aQ=0
    for j in np.ndindex(*dims):
        k=np.array([2*np.pi*a/L for a,L in zip(j,dims)]); p=k+np.pi; ek=(2-2*np.cos(k)).sum(); ph=np.exp(1j*co@p)/np.sqrt(V)
        a=(np.abs(ph@B)**2).sum(); Cc=0
        for e in bd:
            y=np.array([b for _,b in e]); D1=ph@(occ[y]*B+occ*B[y]); Cc+=(np.abs(D1)**2).sum()
        sC+=Cc/V
        if ek<1e-9: aQ=a; continue
        if ek<w-1e-9: r=a*(w-ek)**2/(4*ek*Cc); worst=max(worst,r)
        if ek<w0-1e-9: worst0=max(worst0,a*(w0-ek)**2/(4*ek*Cc))
    if D==1: bad+=(w<w0-1e-9)+(worst>1+1e-9)+(aQ>1e-20)+(abs(sC-2*d*q)>1e-10)+(E2+E1<2*E)
    print(f"{dims} N {N} D {D}: w {w:.4f} >= 2d(1-2rho) {w0:.4f} {w>=w0-1e-9} | convex {E2+E1-2*E:+.4f} | a_Q {aQ:.1e} | max a/bound: exact w {worst:.3f}, uniform w {worst0:.3f} | mean C - 2d q {sC-2*d*q:+.1e}",flush=True)
def two(L,D):
    g=np.minimum(np.arange(L),L-np.arange(L)); r=np.array(np.meshgrid(g,g,g,indexing='ij')); nn=(r.sum(0)==1); z=(r.sum(0)==0)
    hop=lambda u:sum(np.roll(u,t,a) for a in range(3) for t in (1,-1))
    def A(v): u=v.reshape(L,L,L).copy(); u[z]=0; o=-2*hop(u)+2*D*nn*u; o[z]=0; return (o-20*u).ravel()          # shifted: the empty place stays at 0
    w,v=sl.eigsh(sl.LinearOperator((L**3,L**3),matvec=A,dtype=float),1,which='SA',tol=1e-12,v0=np.where(z,0,1.).ravel()); u=np.abs(v[:,0]).reshape(L,L,L)
    G=np.real(np.fft.ifftn(np.abs(np.fft.fftn(u))**2)); G*=2/L**3/G[0,0,0]; LG=6*G-hop(G); rho=2/L**3; return [LG[t]/rho**2 for t in ((1,1,0),(2,0,0),(1,1,1))]
def ring(path):
    """thermal coherence of a ring, all particle numbers, against the output of sse.c (format of the folder data)"""
    h=open(path).readline().split(); n=int(h[1]); D=float(h[5]); mu=2*float(h[7]); be=float(h[9]); d=np.loadtxt(path); g=d[:,3:].mean(1); er=d[:,3:].std(1)/np.sqrt(d.shape[1]-4)
    V,co,ix,bd=system((n,)); Z=0; G=np.zeros(n); off=None
    for N in range(n+1):
        s,H=ham(V,N,bd[0],D); w,v=np.linalg.eigh(H.toarray()); p=np.exp(-be*(w-mu*N)); Z+=p.sum(); R=(v*p)@v.T; G[0]+=(np.diag(R)*(s&1)).sum()
        for r in range(1,n):
            m=np.nonzero(((s&1)==0)&((s>>r)&1==1))[0]; G[r]+=R[m,np.searchsorted(s,s[m]^((1<<r)|1))].sum()
    G/=Z; t=np.abs(g-G)/er; ok=t.max()<5; print(f"ring of {n}: exact G",np.round(G,5),"Monte Carlo",np.round(g,5),f"largest deviation {t.max():.1f} errors",("ok" if ok else "WRONG")); sys.exit(int(not ok))
if __name__=="__main__":
    if len(sys.argv)>1: ring(sys.argv[1])
    for dims,N in (((8,),2),((12,),4),((4,4),2),((4,4),4),((4,4),6),((4,4,2),3)): test(dims,N,1.)
    test((4,4),4,1.15); test((4,4),4,0.); print("   control: for D other than 1 the value a_Q is not zero")
    for L in (8,12,16): print("two particles, D = 1, L",L,"LG/rho^2 at (110),(200),(111):",np.round(two(L,1.),3))
    print("peak MB %.0f; %s"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6,"ALL OK" if not bad else "WRONG")); sys.exit(int(bad>0))
