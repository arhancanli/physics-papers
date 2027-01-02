# FLOATING POINT test of Lemma 2 (fields that mirrors remove) straight from its statement.
# Ring of n sites, hopping t with signs, on-site term U(n_u-1/2)(n_d-1/2).  Window [0,s].  Letters al,be,al',be' = (t/s)^(1/2) * time integrals of c+_x, c_x, c_y, c+_y.
#   T_phi = Tord[ prod rho ],  rho = 1 + sin(phi)(al*be - al'*be') - (1-cos(phi))(1 - P - Q + 2 P*Q),  P = sg*al*al',  Q = -sg*be*be'  (sg = sign of the hop)
# T_phi is applied to a vector without any time grid: the functions Tord[letters of a subset] solve a linear system of equations in time, summed by its Taylor series.
# Claim: largest |eigenvalue| of T_phi over ALL particle numbers <= exp(-s E0), E0 the lowest energy over all particle numbers.
# Good rings: 4 and 8 sites with flux pi, 6 sites without flux.  Controls (wrong flux) must fail.
import numpy as np, itertools, sys, resource
from math import comb
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
def guard():
    if peak()>280: print('STOP: memory',peak()); sys.exit(3)
class Ring:
    def __init__(R,n,flux,U,t=1.0):
        R.n=n; R.U=U; R.sg=[1]*n; R.sg[n-1]=-1 if flux else 1; R.t=t
        R.B=[[s for s in range(2**n) if bin(s).count('1')==k] for k in range(n+1)]; I=[{s:i for i,s in enumerate(b)} for b in R.B]
        R.c=[[None]*(n+1) for _ in range(n)]
        for x in range(n):
            for k in range(1,n+1):
                m=np.zeros((len(R.B[k-1]),len(R.B[k])))
                for j,s in enumerate(R.B[k]):
                    if s>>x&1: m[I[k-1][s^(1<<x)],j]=(-1)**bin(s&((1<<x)-1)).count('1')
                R.c[x][k]=m
        R.h=[np.zeros((len(b),len(b))) for b in R.B]
        for k in range(1,n+1):
            for i in range(n):
                m=R.c[i][k].T@R.c[(i+1)%n][k]; R.h[k]-=t*R.sg[i]*(m+m.T)
        R.occ=[np.array([[s>>i&1 for i in range(n)] for s in b],float)-.5 for b in R.B]
        R.D={}
    def d(R,a,b):
        if (a,b) not in R.D: R.D[a,b]=R.U*(R.occ[a]@R.occ[b].T)
        return R.D[a,b]
    def H(R,v,a,b): return R.h[a]@v+v@R.h[b]+R.d(a,b)*v
    def let(R,l,v,a,b):      # letter (site, spin, dagger)
        x,s,dg=l
        if s==0:
            if dg: return (R.c[x][a+1].T@v,a+1,b) if a<R.n else (None,0,0)
            return (R.c[x][a]@v,a-1,b) if a>0 else (None,0,0)
        g=(-1)**a
        if dg: return (g*v@R.c[x][b+1],a,b+1) if b<R.n else (None,0,0)
        return (g*v@R.c[x][b].T,a,b-1) if b>0 else (None,0,0)
    def e0(R):
        best=9e9
        for a in range(R.n+1):
            for b in range(a,R.n+1):
                N=len(R.B[a])*len(R.B[b])
                if R.n==8 and not (a==b==4): continue     # Lieb: the lowest energy is at half filling, S_z=0 (checked below for n=4,6)
                best=min(best,R.low(a,b)); guard()
        return best
    def low(R,a,b,m=70):
        rng=np.random.default_rng(5); sh=(len(R.B[a]),len(R.B[b])); N=sh[0]*sh[1]; m=min(m,N); v=rng.normal(size=sh); v/=np.linalg.norm(v); V=[v]; al=[]; be=[]
        for k in range(m):
            w=R.H(V[-1],a,b); al.append((w*V[-1]).sum())
            for u in V: w=w-(w*u).sum()*u
            for u in V: w=w-(w*u).sum()*u
            nb=np.linalg.norm(w)
            if nb<1e-10 or k==m-1: break
            be.append(nb); V.append(w/nb)
        R.gv=None; e,q=np.linalg.eigh(np.diag(al)+np.diag(be[:len(al)-1],1)+np.diag(be[:len(al)-1],-1)); R.gv=sum(q[i,0]*V[i] for i in range(len(al))); return e[0]
def rho_terms(phi,sg,z):
    f=np.cos(phi); g=np.sin(phi); r=z        # z = (t/s)^(1/2): one factor for every letter;  order of letters 0 al, 1 be, 2 al', 3 be'
    return [((),f),((0,1),g*r**2),((2,3),-g*r**2),((0,2),(1-f)*sg*r**2),((1,3),-(1-f)*sg*r**2),((0,1,2,3),-2*(1-f)*r**4)]
def apply(R,s,F,v,a,b,K=14):
    # F: list of (x,y,sign,spin,phi), x in the even sublattice
    L=[]; T=[]
    for x,y,sg,sp,ph in F:
        o=len(L); L+=[(x,sp,1),(x,sp,0),(y,sp,0),(y,sp,1)]; T.append([(tuple(o+i for i in m),c) for m,c in rho_terms(ph,sg,(R.t/s)**.5)])
    coef={}
    for cb in itertools.product(*T):
        m=sum((c[0] for c in cb),()); coef[m]=coef.get(m,0)+np.prod([c[1] for c in cb])
    subs={()}
    for m in coef:
        for k in range(len(m)+1): subs.update(itertools.combinations(m,k))
    subs=sorted(subs,key=len); nrm=max(np.abs(R.h[a]).sum(1).max()+np.abs(R.h[b]).sum(1).max()+abs(R.U)*R.n/4,1); q=max(1,int(np.ceil(s*nrm/1.5))); dt=s/q
    psi={():(v,a,b)}
    for step in range(q):
        term=dict(psi); tot=dict(psi)
        for k in range(1,K+1):
            new={}
            for S in subs:
                w=None
                if S in term: u,p,r=term[S]; w=-R.H(u,p,r); sec=(p,r)
                for i,j in enumerate(S):
                    S2=S[:i]+S[i+1:]
                    if S2 in term:
                        u,p,r=term[S2]; y,p2,r2=R.let(L[j],u,p,r)
                        if y is None: continue
                        y=(-1)**i*y; w=y if w is None else w+y; sec=(p2,r2)
                if w is not None: new[S]=(w*dt/k,*sec)
            term=new
            for S,(u,p,r) in new.items(): tot[S]=(tot[S][0]+u,p,r) if S in tot else (u,p,r)
        psi=tot
    out=0
    for m,c in coef.items():
        if m in psi: u,p,r=psi[m]; assert (p,r)==(a,b); out=out+c*u
    return out
def top(R,s,F,a,b,m=12,start=None):     # Lanczos for the self-adjoint T_phi: returns largest |eigenvalue| found (a lower bound for the norm)
    sh=(len(R.B[a]),len(R.B[b])); v=start if start is not None else np.random.default_rng(3).normal(size=sh); v=v/np.linalg.norm(v); V=[v]; A=[]; asym=0
    M=[]
    for k in range(min(m,sh[0]*sh[1])):
        w=apply(R,s,F,V[-1],a,b); M.append([ (u*w).sum() for u in V]); w2=w.copy()
        for u in V: w2=w2-(w2*u).sum()*u
        for u in V: w2=w2-(w2*u).sum()*u
        nb=np.linalg.norm(w2)
        if nb<1e-11*np.linalg.norm(w)+1e-300 or k==m-1: break
        V.append(w2/nb)
    n=len(M); Q=np.zeros((n,n))
    for k in range(n):
        for i in range(len(M[k])): Q[i,k]=M[k][i]; Q[k,i]=M[k][i]
    guard(); return np.abs(np.linalg.eigvalsh(Q)).max()
def dense(R,s,F,a,b):       # whole matrix of T_phi in one sector (batch of unit vectors)
    sh=(len(R.B[a]),len(R.B[b])); N=sh[0]*sh[1]; M=apply(R,s,F,np.eye(N).reshape(N,*sh),a,b).reshape(N,N); return M
def main():
    rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 7); pi=np.pi
    R=Ring(4,True,3.0); F=[(2,1,1,0,.7),(2,1,1,1,-.7)]; M=dense(R,.3,[],2,2); H=np.array([R.H(u.reshape(6,6),2,2).ravel() for u in np.eye(36)]); e,q=np.linalg.eigh(H); T=dense(R,.3,F,2,2)
    print('T_0 = exp(-sH): largest error %.1e;  T_phi self-adjoint: %.1e'%(np.abs(M-(q*np.exp(-.3*e))@q.T).max(),np.abs(T-T.T).max()),flush=True)
    cut={4:[(2,1),(0,3)],6:[(2,3),(0,5)],8:[(2,1),(4,3),(6,5),(0,7)]}      # bonds of one class, even site first; the last one carries the turned hop
    sg=lambda n,flux,i:-1 if flux and i==len(cut[n])-1 else 1
    both=lambda n,flux,i,f:[(*cut[n][i],sg(n,flux,i),0,f),(*cut[n][i],sg(n,flux,i),1,-f)]
    wrong=[]
    def show(n,flux,good,N,bad,wo,x):
        if (good and (bad or x>1e-7)) or (not good and x<1e-4): wrong.append(n)
        print('ring %d, flux %s, %s: %d random cases, above %d, largest log(norm T_phi / norm T_0) = %.3e;  phi = pi on one bond: %.3e'%(n,'pi' if flux else '0 ',"good   " if good else "CONTROL",N,bad,wo,x),flush=True)
    for flux,good in ((True,True),(False,False)):       # all 25 sectors, whole matrices
        bad=0; wo=-9; N=10
        for c in range(N):
            U=rng.uniform(-4,12); s=rng.uniform(.1,1.); f=rng.uniform(-3.1,3.1,2); i=c%2; R=Ring(4,flux,U); E0=min(R.low(a,b) for a in range(5) for b in range(a,5))
            if c<8: F=[(*cut[4][i],sg(4,flux,i),0,f[0])]; secs=[(a,b) for a in range(5) for b in range(5)]
            else: F=both(4,flux,i,f[0]) if c==8 else [(*cut[4][k],sg(4,flux,k),0,f[k]) for k in (0,1)]; secs=[(2,2),(1,2)]
            x=max(np.log(np.abs(np.linalg.eigvalsh(dense(R,s,F,a,b))).max()) for a,b in secs)+s*E0; bad+=x>1e-7; wo=max(wo,x)
        R=Ring(4,flux,3.0); E0=min(R.low(a,b) for a in range(5) for b in range(a,5)); show(4,flux,good,N,bad,wo,np.log(np.abs(np.linalg.eigvalsh(dense(R,.1,both(4,flux,0,pi),2,2))).max())+.1*E0)
    for n,flux,good in ((6,False,True),(6,True,False),(8,True,True),(8,False,False)):
        bad=0; wo=-9; N=4 if n==6 else 2; h=(n//2,n//2)
        for c in range(N+1):
            U=rng.uniform(0,8) if c<N else 2.0; s=rng.uniform(.1,.6) if c<N else .1; R=Ring(n,flux,U); E0=R.low(*h); g=R.gv; f=rng.uniform(-3.1,3.1)
            if n==6 and c==0: E0=min(R.low(a,b) for a in range(7) for b in range(a,7)); print('   ring 6: lowest energy over all numbers minus that at (3,3): %.1e'%(E0-R.low(*h)))
            F=[(*cut[n][c%2],sg(n,flux,c%2),0,f)] if c<N else [(*cut[n][0],1,0,pi)]
            x=np.log(top(R,s,F,*h,14,start=g))+s*E0
            if c<N: bad+=x>1e-7; wo=max(wo,x)
        show(n,flux,good,N,bad,wo,x)
    print('peak MB %.0f'%peak(),'ok' if not wrong else 'BAD'); sys.exit(1 if wrong else 0)
main()
