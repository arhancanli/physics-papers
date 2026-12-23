# Test set two, floating point, written separately from set one: Gaussian domination, Theorem 2.1 and the uniqueness lemma by exact diagonalisation. Lattices with a period 2
# have two bonds with independent phases between neighbours; there the true constants are used (largest eigenvalue of a star with the actual weights, (h^2)_xx actual).
import numpy as np, sys, resource, itertools
from functools import reduce
from scipy.linalg import solve_sylvester
from scipy.optimize import minimize
rng=np.random.default_rng(77)
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>500: print("STOP memory",m); sys.exit(1)
He=lambda M:(M+M.conj().T)/2
def fun(M,f): l,u=np.linalg.eigh(He(M)); return (u*f(l))@u.conj().T
def torus(dims):
    st=list(np.ndindex(*dims)); ix={c:i for i,c in enumerate(st)}; b=[]
    for c in st:
        for m in range(len(dims)): e=list(c); e[m]=(e[m]+1)%dims[m]; b.append((ix[c],ix[tuple(e)]))
    return len(st),b,np.array([(-1)**sum(c) for c in st])
class Sector:
    def __init__(s,V,N):
        c=[sum(1<<i for i in q) for q in itertools.combinations(range(V),N)]; pos={v:i for i,v in enumerate(c)}; s.n=len(c); s.el={}
        for x in range(V):
            for y in range(V):
                if x!=y:
                    k=[i for i,v in enumerate(c) if v>>y&1 and not v>>x&1]; s.el[x,y]=(np.array([pos[c[i]^(1<<x)^(1<<y)] for i in k],int),np.array(k,int))   # S+_x S-_y
    def ham(s,h):
        M=np.zeros((s.n,s.n),complex)
        for (x,y),(t,k) in s.el.items():
            if abs(h[x,y])>0: M[t,k]-=h[x,y]
        return M
def hopm(V,b,A):
    h=np.zeros((V,V),complex)
    for (x,y),a in zip(b,A): h[x,y]+=np.exp(1j*a); h[y,x]+=np.exp(-1j*a)
    return h
def star(weights):                                                          # largest eigenvalue of S+_0 sum w_i S-_i + h.c.
    k=len(weights); low=np.array([[0,1.],[0,0]]); K=sum(w*reduce(np.kron,[low if i==j else np.eye(2) for j in range(k)]) for i,w in enumerate(weights)); return np.linalg.norm(K,2)
def lattice(dims):
    d=len(dims); V,b,ep=torus(dims); secs=[Sector(V,N) for N in range(1,V//2+1)]; h0=hopm(V,b,np.zeros(len(b)))
    en=lambda h:min(np.linalg.eigvalsh(s.ham(h))[0] for s in secs); E0=en(h0); half=np.linalg.eigvalsh(secs[-1].ham(h0))[0]
    print("LATTICE",dims,"E(0) = %.6f, half filling %.6f"%(E0,half)); return d,V,b,ep,secs,h0,en,E0
def pieces(d,V,ep,h,w,s,j,ns=24):
    """tight version of Theorem 2.1 (exact lambda and Tr Z, Gauss-Legendre in sigma for Tr Z, midpoint for lambda) and the stated one"""
    D=2*d*np.eye(V)-h; W=np.diag(w).astype(complex); mu=np.sqrt(j); hh=s/ns; e2=np.ones(V); gain=tr=0
    for i in range(ns):
        Di=np.linalg.inv(D-(i+.5)*hh*W); om=fun((Di+ep[:,None]*Di*ep)/2,lambda l:l**-.5); z=np.diag(solve_sylvester(om,om,W)).real
        gain+=hh/2*np.sum(w/(e2+hh/2*z/mu)); e2=e2+hh*z/mu; tr+=hh*z.sum()
    ph=np.diag(fun(D,lambda l:(2*d/(l*(4*d-l)))**.5)).real; om0=np.sqrt(np.diag((4*d*d*np.eye(V)-h@h)/(2*d)).real); kap=om0/(2*mu)
    sg=(np.arange(200)+.5)*s/200; g2=sum(w[x]/2*np.sum(1/(1+kap[x]*np.log(1/(1-sg))))*s/200 for x in range(V)); return gain,mu*tr,g2,mu*(1-np.sqrt(1-s))*np.sum(w*ph)
def scaled(D,w): q=fun(D,lambda l:l**-.5); return w/np.linalg.eigvalsh(He(q@np.diag(w)@q))[-1]
def theorem1(dims,starts,steps):
    d,V,b,ep,secs,h0,en,E0=lattice(dims); best=[(-9,),(-9,)]; viol=0; cnt=0; bad=0
    def ev(p):
        h=hopm(V,b,p[:len(b)]); D=2*d*np.eye(V)-h; l1=np.linalg.eigvalsh(D)[0]
        if l1<1e-5: return -9,-9,0
        w=scaled(D,np.exp(np.clip(p[len(b):-1],-6,0))); s=1/(1+np.exp(-p[-1])); s=min(max(s,.003),.97)
        j=max(star([abs(v) for v in h[x] if abs(v)>1e-9]+[0.]) for x in range(V)) if len(set(dims))>1 or 2 in dims else np.sqrt(d*(d+1))
        g,pr,g2,pr2=pieces(d,V,ep,h,w,s,j); dE=en(h)-E0; return (g-dE)/pr,(g2-dE)/pr2,(1.35*g-dE)/pr
    for q in range(starts):
        p=np.concatenate([rng.uniform(-np.pi,np.pi,len(b))*rng.choice([1,.3]),-3*rng.random(V)*rng.choice([0,1]),[rng.normal()]]); a=ev(p); step=.5
        for i in range(steps):
            t=p+step*rng.normal(size=len(p))*(rng.random(len(p))<.3); c=ev(t); cnt+=1
            for k in (0,1):
                if c[k]>1+1e-6: viol+=1
                if c[k]>best[k][0]: best[k]=(c[k],)
            if c[0]>a[0]: a,p=c,t; step*=1.15
            else: step*=.97
    print("RESULT Theorem 2.1",dims,"evaluations",cnt,"violations",viol,"| climbed needed/allowed: exact lambda, Tr Z %.4f; as stated %.4f"%(best[0][0],best[1][0]),flush=True); guard()
def control_W(dims,n=60):                                                       # W not below Delta_A: must fail if factor large enough
    d,V,b,ep,secs,h0,en,E0=lattice(dims); f=[]
    for _ in range(n):
        A=rng.uniform(-np.pi,np.pi,len(b)); h=hopm(V,b,A); D=2*d*np.eye(V)-h; w=scaled(D,np.ones(V)); ph=np.diag(fun(D,lambda l:(2*d/(l*(4*d-l)))**.5)).real; j=np.sqrt(d*(d+1)) if 2 not in dims else max(star([abs(v) for v in h[x] if abs(v)>1e-9]+[0.]) for x in range(V))
        f.append((en(h)-E0,w.sum(),np.sqrt(j)*np.sum(w*ph)))
    f=np.array(f); sg=np.linspace(0,.9,400); 
    print("CONTROL Theorem 2.1 with the price dropped (needed gain sup_s without price vs energy):",dims,"max gain/energy = %.3f (above 1 = fails as it must); price factor at which the simplest bound s->0.. first fails: %.3f"%((.5*.9*f[:,1]/f[:,0]).max(),max(np.max((.5*sg*w-e)/((1-np.sqrt(1-sg))*p+1e-300)) for e,w,p in f)))
def infrared(dims):                                                              # first order in the strength, state = ground state at A = 0, worst case over ALL even Hermitian Z >= 0 (an eigenvalue)
    d,V,b,ep,secs,h0,en,E0=lattice(dims); s=secs[-1]; e,u=np.linalg.eigh(s.ham(h0)); v=u[:,0]; C=np.eye(V,dtype=complex)/2
    for (x,y),(t,k) in s.el.items(): C[y,x]=np.vdot(v[t],v[k])                  # C_xy = <S-_x S+_y>
    l,q=np.linalg.eigh(2*d*np.eye(V)-h0); om=(q*np.sqrt(np.clip(l*(4*d-l),0,None)/(2*d)))@q.conj().T; M=om@C+C@om; M=(M+ep[:,None]*M*ep)/2; st=-2*E0/V; js=star([abs(z) for z in h0[0] if abs(z)>0])
    print("RESULT first order in the strength without field",dims,": needed/allowed with the true star energy %.4f, with j %.4f ; j=%.4f, star energy %.4f (price/1.5 fails: %s)"%(np.linalg.eigvalsh(He(M))[-1]/np.sqrt(st),np.linalg.eigvalsh(He(M))[-1]/np.sqrt(js),js,st,np.linalg.eigvalsh(He(M))[-1]/np.sqrt(st)*1.5>1))
def domination(dims,n):                                                         # lowest eigenvalue of H_A(h) - E(0), minimised over h (and A); control with 0.8|h|^2
    V,b,ep=torus(dims); low=np.array([[0,1.],[0,0]]); S=[reduce(np.kron,[low if y==x else np.eye(2) for y in range(V)]) for x in range(V)]; nb=len(b); SS={(x,y):S[x].T@S[y] for x,y in b}
    base=-sum(SS[q]+SS[q].T for q in b); E0=np.linalg.eigvalsh(base)[0]
    def f(p,c):
        A,h=p[:nb],p[nb:2*nb]+1j*p[2*nb:]; M=np.zeros_like(base,dtype=complex); 
        for i,(x,y) in enumerate(b): M-=np.exp(1j*A[i])*SS[x,y]+np.conj(h[i])*(S[x]-np.exp(1j*A[i])*S[y])
        M=M+M.conj().T; w,u=np.linalg.eigh(M); v=u[:,0]; g=np.empty(3*nb)
        for i,(x,y) in enumerate(b):
            hb=np.vdot(v,SS[x,y]@v)*np.exp(1j*A[i]); sx=np.vdot(v,S[x]@v); sy=np.vdot(v,S[y]@v)*np.exp(1j*A[i]); db=sx-sy
            g[i]=2*hb.imag+2*(np.conj(h[i])*1j*sy).real; g[nb+i]=-2*db.real+2*c*h[i].real; g[2*nb+i]=-2*db.imag+2*c*h[i].imag
        return w[0]+c*np.sum(abs(h)**2)-E0,g
    r=[];rc=[]
    for _ in range(n):
        p=np.concatenate([rng.uniform(-np.pi,np.pi,nb),rng.normal(size=2*nb)*.4]); r.append(minimize(f,p,args=(1.,),jac=True,method="L-BFGS-B",options=dict(maxiter=60)).fun); rc.append(minimize(f,p*.7,args=(.8,),jac=True,method="L-BFGS-B",options=dict(maxiter=60)).fun)
    print("RESULT Gaussian domination",dims,"smallest value found of min spec H_A(h) - E(0): %.2e ; CONTROL with 0.8|h|^2: %.3f"%(min(r),min(rc)),flush=True); guard()
print("star constants: 4 equal weights %.5f = 6^(1/2), 6 equal %.5f = 12^(1/2); (1,1,2): %.5f; (2,2,2): %.5f; (2,1,1,1,1): %.5f"%(star([1]*4),star([1]*6),star([1,1,2]),star([2]*3),star([2,1,1,1,1])))
domination((4,),12); domination((6,),4)
for q in ((4,),(6,),(4,2),(2,2,2)): infrared(q)
theorem1((4,),4,500); theorem1((4,2),4,500); theorem1((2,2,2),4,500)
control_W((4,2)); control_W((2,2,2))
# uniqueness: E(A) = E(0) only for pure gauge
for dims in ((4,),(4,2),(2,2,2)):
    d,V,b,ep,secs,h0,en,E0=lattice(dims); G=[]
    for t in (1e-2,1e-1,1):
        A=np.array([t if y==(x+0) or i%d==0 else 0. for i,(x,y) in enumerate(b)])/dims[0]; G.append((en(hopm(V,b,A))-E0)/t**2)
    a=rng.uniform(-np.pi,np.pi,V); pure=en(hopm(V,b,np.array([a[x]-a[y] for x,y in b])))-E0
    print("RESULT uniqueness",dims,"(E(twist t)-E(0))/t^2 at t = 0.01, 0.1, 1:",np.round(G,5)," pure gauge:%.1e"%pure)
print("END rss MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
