# Stationary beams: growth law, any line, rows of atoms, one quantum, small errors. Written from the statements alone. FLOATING POINT. Markov devices, jump operator L_beam lowers K by one.
import numpy as np, scipy.linalg as sl, scipy.optimize as so, resource
rng=np.random.default_rng(77); ok=True
c=lambda n:np.cos(np.pi/(n+2)); lim=lambda n:2*c(n)/(1-c(n))**2
class Dev:                       # K given: only the sector of charge -1 is kept (no zero eigenvalue there); K=None: whole space (driven controls)
    def __init__(s,H,Lb,others,K=None):
        d=H.shape[0];I=np.eye(d);s.Lb=Lb;s.d=d
        G=-1j*(np.kron(H,I)-np.kron(I,H.T))
        for L in [Lb]+others: G=G+np.kron(L,L.conj())-.5*np.kron(L.conj().T@L,I)-.5*np.kron(I,(L.conj().T@L).T)
        m=np.abs(G).max(); i0=np.arange(d*d) if K is None else np.nonzero((K[:,None]==K[None,:]).reshape(-1))[0]
        A=G[np.ix_(i0,i0)]; A[-1]=np.eye(d).reshape(-1)[i0]*m; rhs=np.zeros(len(i0),complex); rhs[-1]=m   # last equation replaced by trace 1
        r=np.zeros(d*d,complex); r[i0]=np.linalg.solve(A,rhs); s.rho=r.reshape(d,d); s.F=np.trace(Lb.conj().T@Lb@s.rho).real
        a=(Lb@s.rho).reshape(-1); l=Lb.conj().reshape(-1)      # Tr[L^+ Y] = sum conj(L_ij) Y_ij
        ix=np.arange(d*d) if K is None else np.nonzero((K[:,None]-K[None,:]==-1).reshape(-1))[0]
        if K is not None: assert np.abs(np.delete(a,ix)).max()<1e-9*max(1,np.abs(a).max())
        s.G=G[np.ix_(ix,ix)];s.a=a[ix];s.l=l[ix];s.I=np.eye(len(ix))
    def S(s,om): return 2*np.real(s.l@np.linalg.solve(1j*om*s.I-s.G,s.a))
    def N(s,y): return 2*np.real(s.l@np.linalg.solve(y*s.I-s.G,s.a))
    def X(s,y): u=np.linalg.solve(y*s.I-s.G,s.a); return 2*y*np.real(s.l@np.linalg.solve(y*s.I-s.G,u))   # = -y dN/dy
sm=np.array([[0,1],[0,0]],complex)
def op(j,n,o):
    M=np.eye(1)
    for i in range(n): M=np.kron(M,o if i==j else np.eye(2))
    return M
def chain(g,x):
    n=len(g); Ls=[np.sqrt(g[j])*op(j,n,sm) for j in range(n)]; H=np.zeros((2**n,2**n),complex); acc=np.zeros_like(H)
    for L in Ls: H+=(L.conj().T@acc-acc.conj().T@L)/2j; acc=acc+L
    return Dev(H,acc,[np.sqrt(x[j]*g[j])*op(j,n,sm).T for j in range(n)],np.array([bin(i).count('1') for i in range(2**n)]))
print("1. chain of n atoms, decay R^j, pump 3R^j: S at the centre against (4/3)((25/16)^n-1)")
for n in (1,2,3):
    e=4/3*((25/16)**n-1); ok&=abs(chain([1e4**j for j in range(n)],[3]*n).S(0)-e)<1e-3; print("   n=%d exact limit %.6f :"%(n,e)," ".join("R=%g: %.5f"%(R,chain([R**j for j in range(n)],[3]*n).S(0)) for R in (1,10,100,1000,1e4)))
print("   law and limits at each n: C limit of a Lorentzian line", [round(lim(n),1) for n in (1,2,3)], "-> all chains n<=3 below it")
ns=[n for n in range(1,60) if 4/3*((25/16)**n-1)>lim(n)]; print("   chain formula above the Lorentzian limit from n =",ns[0], "(%.0f against %.0f)"%(4/3*((25/16)**ns[0]-1),lim(ns[0])))
d=chain([1,300,9e4],[3]*3); print("   line of the chain n=3, R=300: S at frequencies 0, 30, 9e3, 9e5, 1e8:"," ".join("%.4f"%d.S(o) for o in (0,30,9e3,9e5,1e8)),"(staircase 3.753, 1.922, .75, 0); flux %.3g, a single Lorentzian with this C and flux would have half width %.3g, real half width of the top step about 2"%(d.F,2*d.F/d.S(0)))
def worst(D,n,ys):   # largest X/(N+1/2)/c, and growth law 4
    a=n/(n+2);k=1/np.tan(np.pi/(2*(n+2)))**2
    w=max(D.X(y)/(D.N(y)+.5) for y in ys)/c(n); N=np.array([D.N(y) for y in ys])+1; v=0
    for i in range(len(ys)): v=max(v,max(N[i]/(k*(ys[i:]/ys[i])**a*N[i:])))
    return w,v
ys=np.logspace(-4,8,97)
print("   law 3 on the chains (ratio to the law, must be <=1):"," ".join("n=%d R=%g: %.3f"%((n,R)+worst(chain([R**j for j in range(n)],[3]*n),n,ys)[:1]) for n in (1,2,3) for R in (2,30)))
d=chain([100.**j for j in range(4)],[3]*4); print("   figure, n=4, rates 1,1e2,1e4,1e6, (log10 of the frequency, S):"," ".join("(%.2f,%.3f)"%(o,d.S(10.**o)) for o in np.arange(-2,8.01,.2)))
print("2. random stationary devices with inner states, K=0..n")
def rnd(n,inner,p=None):
    dims=[inner]*(n+1);d=sum(dims);K=np.repeat(np.arange(n+1),inner)
    m=lambda s:(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))*(K[:,None]-K[None,:]==s)*np.exp(rng.normal())
    H=m(0);H=H+H.conj().T; return Dev(H*rng.integers(0,2),m(-1),[m(1),m(0)*rng.integers(0,2),m(-1)*.3*rng.integers(0,2)],K)
for n in (1,2,3,4):
    w=v=C=0
    for t in range(60):
        D=rnd(n,int(rng.integers(1,4 if n<4 else 3))); y0=D.F; a,b=worst(D,n,y0*np.logspace(-4,4,65)); w=max(w,a);v=max(v,b); C=max(C,max(D.S(o) for o in D.F*np.linspace(-6,6,121)))
    ok&=w<=1 and v<=1 and (n>1 or C<=1+1e-9); print("   n=%d: law 3 ratio %.3f, law 4 ratio %.3f, best photons per mode %.3f"%(n,w,v,C))
print("3. theorem 5: n=1 with two inner states per level, climbing for the photons in one mode (law: <= 1)")
def par(x):
    i=0;K=np.array([0,0,1,1])
    def g(s):
        nonlocal i; M=np.zeros((4,4),complex); idx=np.argwhere(K[:,None]-K[None,:]==s); z=x[i:i+len(idx)]+1j*x[i+len(idx):i+2*len(idx)]; i+=2*len(idx); M[idx[:,0],idx[:,1]]=z; return M
    H=g(0);H=H+H.conj().T; return Dev(H,g(-1),[g(1),g(0),g(-1)],K)
top=0
for s in range(6):
    f=lambda x:-max(par(x).S(0),0) ; r=so.minimize(f,rng.normal(size=16+8*4+16)*.7,method="L-BFGS-B",options=dict(maxiter=80)); top=max(top,-r.fun)
ok&=top<=1+1e-9; print("   largest S after climbing %.6f"%top)
print("4. ladders and a laser")
def ladder(down,up):
    n=len(down);d=n+1; L=np.diag(np.sqrt(down),1).astype(complex); P=np.diag(np.sqrt(up),-1).astype(complex); return Dev(np.zeros((d,d)),L,[P],np.arange(d))
for n in (2,4,8,16):
    k=np.arange(1,n+1); D=ladder(k*1.0,.5*(n+1)*np.ones(n)); print("   ordinary laser cut at n=%d (loss k, flat pump): C %.2f, limit %.1f, flux %.2f"%(n,D.S(0),lim(n),D.F),end=";")
print()
print("5. CONTROLS that must fail")
for Om in (.02,.1,.5):
    D=Dev(Om*(sm+sm.T),sm.astype(complex),[]); w=worst(D,1,np.logspace(-6,2,65)); print("   a) two-level atom driven from outside, Rabi %.2f: law 3 ratio %.3f, law 4 ratio %.3f"%(Om,*w), "VIOLATED as it must" if w[0]>1 else "FAIL")
D=ladder(np.sin(np.pi*np.arange(1,17)/17)**2+.3,np.sin(np.pi*np.arange(1,17)/17)**2+.3)
for m in (1,2,4,16): w=worst(D,m,D.F*np.logspace(-4,3,80)); print("   b) 16-quanta ladder (C=%.0f) counted as n=%d: law 3 ratio %.3f"%(D.S(0),m,w[0]),"violated" if w[0]>1 else "kept")
f=so.minimize_scalar
from scipy.special import jv,jnp_zeros
def jz(v):
    x=v+1.8557571*v**(1/3) if v>0 else 1.0
    from scipy.optimize import brentq
    g=np.linspace(max(v,1e-3)*1.0000001+1e-3,v+3*max(v,1)**(1/3)+5,4000);h=jv(v,g);i=np.argmax(h[:-1]*h[1:]<0);return brentq(lambda t:jv(v,t),g[i],g[i+1])
ff=lambda mu:so.minimize_scalar(lambda v:(v+1+mu)/jz(v),bounds=(-.95,200*(1+mu)**1.0),method="bounded",options=dict(xatol=1e-9)).fun
best=lambda mu:min(ff(mu),min((v+1+mu)/jz(v) for v in np.r_[np.linspace(-.9,5,60),np.logspace(.7,3,60)]))
print("6. f(mu): "," ".join("f(%g)=%.5f"%(m,best(m)) for m in (.32,1,2,5))," 2f/(1-f)^2 at .32: %.3f"%(2*best(.32)/(1-best(.32))**2), " at mu=10: (1-f)mu^2=%.4f (limit .9468)"%((1-best(10))*100))
print("7. ASSUMPTIONS BROKEN A LITTLE")
for fr in (.2,.05,.01,.001):          # part fr of the flux of a one-quantum source (pump=decay, C=1, half width b=1, N_y=1/(1+y), F=1/2) replaced by an outside phase
    N=lambda y:(1-fr)/(1+y)+fr/y; X=lambda y:(1-fr)*y/(1+y)**2+fr/y      # coherent flux fr/2 gives 2*(fr/2)/y
    y=np.logspace(-6,2,4000); bad=y[X(y)>c(1)*(N(y)+.5)]; print("   a) outside phase, share of the flux %.3f: false alarm of law 3 for filter half widths below %.4g of the true half width"%(fr,bad.max() if len(bad) else 0))
def tail(n,eps):                       # largest one-cut coherence (many photons) if level n+1 of the store is occupied with weight eps
    J=np.diag(np.ones(n+1),1)/2;J=J+J.T; w,v=np.linalg.eigh(J); 
    if v[-1,-1]**2<=eps: return w[-1]
    e=np.sqrt(eps); s=np.ones(n+1)/np.sqrt(n+1)
    for _ in range(4000):              # maximise s'J s + e s_n on |s|^2=1-eps
        g=J[:-1,:-1]@s+s; g[-1]+=e/2; s=g/np.linalg.norm(g)*np.sqrt(1-eps)
    return s@J[:-1,:-1]@s+e*s[-1]
for n in (1,2,4,10): print("   b) one more quantum than counted, n=%d: law %.4f; with weight .1/1/5 per cent in level n+1: %.4f %.4f %.4f; law for n+1: %.4f"%((n,c(n))+tuple(tail(n,e) for e in (.001,.01,.05))+(c(n+1),)))
print("ALL OK" if ok else "FAIL"); print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
