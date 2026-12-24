"""Tests of Lemmas 4.5, 4.6, 5.1, 5.2 and Corollary 4.4(i) on 74 systems with 9 to 16 sites.  Floating point, NOT part of any proof.
Written separately from tests_small.py: sparse operators as bit masks, ground state from Lanczos followed by a positive power iteration.
Control: couplings with |D| > 1; for D < -1 the inequality (4.2) must be violated.   usage: python3 tests_large.py"""
import numpy as np, itertools, sys, resource, time
from scipy.sparse.linalg import eigsh, LinearOperator
rng=np.random.default_rng(20261224)
def lattice(dims):
    idx={c:i for i,c in enumerate(itertools.product(*[range(d) for d in dims]))}
    B=set()
    for c,i in idx.items():
        for k,d in enumerate(dims):
            if d<2: continue
            e=list(c); e[k]=(e[k]+1)%d; j=idx[tuple(e)]
            if i!=j: B.add((min(i,j),max(i,j)))
    return len(idx),sorted(B)
def gs(n,B,D,mu,lam):
    N=1<<n; s=np.arange(N,dtype=np.int64)
    bit=[((s>>x)&1).astype(float) for x in range(n)]
    Db=D if np.ndim(D) else [D]*len(B); mux=mu if np.ndim(mu) else [mu]*n
    dg=sum(2*Db[k]*(bit[x]-.5)*(bit[y]-.5) for k,(x,y) in enumerate(B))-sum(mux[x]*bit[x] for x in range(n))
    hop=[(s[bit[x]!=bit[y]],) for x,y in B]
    hop=[(h[0],h[0]^((1<<x)|(1<<y))) for h,(x,y) in zip(hop,B)]
    def H(v):
        v=np.asarray(v).ravel(); w=dg*v
        for a,b in hop: w[a]-=v[b]
        for x in range(n): w-=lam*v[s^(1<<x)]
        return w
    E,U=eigsh(LinearOperator((N,N),matvec=H,dtype=float),k=1,which='SA',v0=np.ones(N),tol=1e-13)
    v=np.abs(U[:,0])+1e-300; c=dg.max()+.5
    for it in range(1500):
        v=c*v-H(v); v/=np.sqrt(v@v)
    r=H(v); E=v@r
    return E,v,s,bit,np.linalg.norm(r-E*v)
def lower(v,s,x):   # S^-_x v : (S^-_x v)(sg)=v(sg+x), x empty
    w=np.zeros_like(v); m=((s>>x)&1)==0; w[m]=v[s[m]|(1<<x)]; return w
def raise_(v,s,x):
    w=np.zeros_like(v); m=((s>>x)&1)==1; w[m]=v[s[m]^(1<<x)]; return w
def expL(v,s,T,z):  # exp(z sum_T S^-_x) v, factor by factor
    v=v.astype(complex)
    for x in T: v=v+z*lower(v,s,x)
    return v
res=dict(l1=9.,l2=9.,l2r=9.,im=0.,l4=9.,F=0.); cnt=0; ctrl=[]
def case(n,B,D,mu,lam,control=False,name=''):
    global cnt
    E,v,s,bit,err=gs(n,B,D,mu,lam)
    Sm=np.array([lower(v,s,x) for x in range(n)]); Sp=np.array([raise_(v,s,x) for x in range(n)])
    R=Sm+Sp; Yv=Sp-Sm        # Y psi = i(S+ - S-)psi
    r1=R@v; RR=R@R.T; YY=Yv@Yv.T
    off=~np.eye(n,dtype=bool); l1=(YY-np.abs(RR-np.outer(r1,r1)))[off].min()
    if control: ctrl.append((name,D,l1)); return
    res['l1']=min(res['l1'],l1); cnt+=1
    # Lemma 4.6 on random sets
    for _ in range(10):
        T=np.nonzero(rng.random(n)<.5)[0]
        if len(T)<2: continue
        res['l4']=min(res['l4'],(YY[np.ix_(T,T)].sum()-(RR-np.outer(r1,r1))[np.ix_(T,T)].sum())/len(T)**2)
        # Lemma 5.2
        rho=np.array([lower(v,s,x)/v for x in T]).sum(0); rem=np.array([raise_(v,s,x)/v for x in T]).sum(0)
        M=r1[T].sum()/2; Y2=YY[np.ix_(T,T)].sum()
        for S in (.003,.01,.03,.1,.3,1.):
            up=-2*S*M+2**.5*S*S*(len(T)+Y2)
            res['l2']=min(res['l2'],up-np.log((v*v*np.exp(-4*S*rho)).sum())); res['l2r']=min(res['l2r'],up-np.log((v*v*np.exp(-4*S*rem)).sum()))
        # zeros of P_sg
        for sg in rng.integers(0,1<<n,3):
            sg=int(sg); fr=[int(x) for x in T if not (sg>>x)&1][:7]
            if len(fr)<2: continue
            co=np.zeros(len(fr)+1)
            for A in range(1<<len(fr)):
                t=sg
                for k,x in enumerate(fr):
                    if (A>>k)&1: t|=1<<x
                co[bin(A).count('1')]+=v[t]
            if np.ndim(D)==0 and D==-1: continue      # all zeros coincide there and are split by rounding
            z=np.roots(co[::-1])
            res['im']=max(res['im'],(np.abs(z.imag)/np.abs(z)).max())
        # F(x,y): zeros in x for y in the upper half-plane must have Im<=0; at D=-1 they form a multiple zero, which rounding splits
        if np.ndim(D)==0 and D==-1: continue
        y=complex(rng.normal(),abs(rng.normal())+.01); Tl=[int(x) for x in T][:6]
        w=expL(v,s,Tl,y); c=[]; u=v.copy(); 
        # <psi,e^{-xL*}w> = <e^{-conj(x) L}psi,w> : coefficients (-1)^k <L^k psi,w>/k!
        f=1.
        for k in range(len(Tl)+1):
            c.append((-1)**k*(u@w)/f); u=sum(lower(u,s,x) for x in Tl); f*=k+1
        z=np.roots(np.array(c)[::-1]); res['F']=max(res['F'],(z.imag/np.abs(z)).max())
t0=time.time()
L16=[('4x4',)+lattice((4,4)),('ring16',)+lattice((16,)),('4x2x2',)+lattice((4,2,2))]
L12=[('3x2x2',)+lattice((3,2,2)),('ring11',)+lattice((11,)),('3x4',)+lattice((3,4)),('3x3',)+lattice((3,3))]
for nm,n,B in L16:
    z=2*len(B)/n
    for D,mu,lam in ((.2,0,1/16),(-.9,.3*z,.05),(.9,-.6*z,.3)): case(n,B,D,mu,lam)
for nm,n,B in L12:
    z=2*len(B)/n
    for D in (-1,-.5,0,.3,1):
        for lam in (.02,1.):
            case(n,B,D,rng.uniform(-1,1)*z,lam)
for _ in range(25):   # random graphs, couplings D_b in [-1,1], site fields
    n=9; B=[(i,j) for i in range(n) for j in range(i) if rng.random()<.35]
    B=sorted(set(B)|{(i,i+1) for i in range(n-1)}); case(n,B,rng.uniform(-1,1,len(B)),rng.uniform(-4,4,n),10**rng.uniform(-2,0))
for D in (1.5,2.5,-1.3,-1.6):
    for nm,n,B in L12[:3]: case(n,B,D,0.,.05,True,nm)
names=dict(l1='(4.2), covariances',l2='Lemma 5.2, insertion (logarithm)',l2r='Lemma 5.2, removal (logarithm)',l4='Lemma 4.6 for random sets')
for k,v in names.items(): print('%-36s smallest margin %.3g'%(v,res[k]))
print('%-36s largest |Im z|/|z| %.3g'%('Lemma 5.1, zeros',res['im'])); print('%-36s largest Im z/|z| %.3g'%('Corollary 4.4(i), zeros of F',res['F']))
print('control |D|>1, margin of (4.2):',', '.join('%s D=%.1f: %.2g'%(a,b,c) for a,b,c in ctrl))
low=[c for a,b,c in ctrl if b<-1]; ok=min(res[k] for k in names)>-1e-9 and res['im']<1e-3 and res['F']<1e-6 and max(low)<0
print('systems',cnt); print('memory MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(1<<20 if sys.platform=='darwin' else 1<<10),file=sys.stderr)
print('RESULT PASS' if ok else 'RESULT FAIL'); sys.exit(0 if ok else 1)
