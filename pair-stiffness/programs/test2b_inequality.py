"""Test 2b. Written from the statements, independently of test1b.
(1) The inequality of Theorem 5.4 for attractive sites on the tori (2), (4), (2,2), minimised over A and h with exact gradients;
    controls: twice the constant, and a non-covariant difference.
    Criteria: for lambda = .05 and .3 no violation at factors g <= 1 on any torus; on the ring (4) both controls are violated for
    every lambda. The other tori are too small for the controls and are only printed. lambda = 1 = |U|/2 is outside the range of the
    theorem: there the bare operator with the classical constant IS violated on the ring (4), and the program checks that it finds this.
(2) Lemma 5.3: the smallest r with N_h >= exp(X_h - r), divided by sum |v_B|^2, for chains of 1 to 5 blocks: no growth with the length.
(3) The pointer identity (6.4) and the Bessel step (6.6).   Time: some minutes, memory about 550 MB."""
import numpy as np, itertools, sys, resource, time
from scipy.optimize import minimize
from scipy.linalg import expm
import scipy.sparse as sp
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>900: print("FAILED memory",m); sys.exit(1)
    return m
rng=np.random.default_rng(11); t0=time.time(); ok=True
def ann(n,i):
    x=np.arange(2**n); s=x[(x>>i)&1==1]; m=np.zeros((2**n,2**n)); m[s^(1<<i),s]=(-1.)**np.array([bin(y&((1<<i)-1)).count('1') for y in s]); return m
def lattice(dims):
    bl=list(itertools.product(*[range(l) for l in dims])); id={b:i for i,b in enumerate(bl)}; bo=[]
    for b in bl:
        for mu,l in enumerate(dims):
            nb=list(b); nb[mu]=(b[mu]+1)%l; bo.append((id[b],id[tuple(nb)],(-1)**sum(b[:mu])*((-1)**(l//2-1) if b[mu]==l-1 else 1)))
    return len(bl),bo
class Ring:
    def __init__(s,V,bo,U,lam):
        n=2*V; s.V,s.bo=V,bo; s.c=[ann(n,i) for i in range(n)]; I=np.eye(2**n); N=[q.T@q for q in s.c]
        s.K=sum(-U*(N[2*B]-I/2)@(N[2*B+1]-I/2)+U/4*I for B in range(V)); s.P=[s.c[2*B+1]@s.c[2*B] for B in range(V)]; s.lam=lam
        s.T=[-lam*sg*sum(s.c[2*B+j].T@s.c[2*Bp+j] for j in (0,1)) for B,Bp,sg in bo]; s.I=I
    def H(s,A):
        M=sum(np.exp(.5j*a)*T for a,T in zip(A,s.T))+0*s.I; return s.K+M+M.conj().T
def pack(s,x): nb=len(s.bo); return x[:nb],x[nb:2*nb]+1j*x[2*nb:3*nb]
def f32(s,x,g,E0,q=1.):
    A,h=pack(s,x); M=sum(np.conj(z)*(s.P[B]-np.exp(1j*q*a)*s.P[Bp]) for (B,Bp,_),a,z in zip(s.bo,A,h))
    w,u=np.linalg.eigh(s.H(A)-g*(M+M.conj().T-(abs(h)**2).sum()*s.I)); y=u[:,0]; ex=lambda O: np.vdot(y,O@y); gr=[]
    for (B,Bp,_),a,z,T in zip(s.bo,A,h,s.T): gr.append(2*np.real(.5j*np.exp(.5j*a)*ex(T)-g*np.conj(z)*(-1j*q*np.exp(1j*q*a))*ex(s.P[Bp])))
    c=[ex(s.P[B])-np.exp(1j*q*a)*ex(s.P[Bp]) for (B,Bp,_),a in zip(s.bo,A)]
    gr+= [-g*(2*np.real(k)-2*z.real) for k,z in zip(c,h)]+[-g*(2*np.imag(k)-2*z.imag) for k,z in zip(c,h)]
    return w[0]-E0,np.array(gr)
print("(1) min over A,h of lowest eigenvalue of H_A-E(0)-g*2Re sum conj(h)(D-e^{iA}D')+g|h|^2, in units of g_cl=2 lam^2/|U|",flush=True)
for dims,starts in (((2,),8),((4,),4),((2,2),2)):
    V,bo=lattice(dims)
    for lam in (.05,.3,1.):
        s=Ring(V,bo,2.,lam); gcl=lam**2; E0=np.linalg.eigvalsh(s.H(np.zeros(len(bo))))[0]; out=[]
        x=rng.normal(size=3*len(bo)); e=1e-6; fv,gv=f32(s,x,gcl,E0); num=[(f32(s,x+e*np.eye(len(x))[i],gcl,E0)[0]-fv)/e for i in range(3)]; assert np.allclose(num,gv[:3],atol=1e-3*max(1,abs(gv).max()))
        for g,q in ((.8,1.),(1.,1.),(1.3,1.),(2.,1.),(.8,0.)):
            best=9
            for k in range(starts):
                x0=np.concatenate([rng.uniform(-2*np.pi,2*np.pi,len(bo)) if k%2 else .3*rng.normal(size=len(bo)),rng.normal(size=2*len(bo))*rng.choice([.1,.5,1.])])
                r=minimize(lambda x:(lambda a:(a[0]/gcl,a[1]/gcl))(f32(s,x,g*gcl,E0,q)),x0,jac=True,method='L-BFGS-B',options=dict(maxiter=150)); best=min(best,r.fun)
            ok=ok and (best>-1e-5 if q and g<=1 and lam<.9 else best<-.05 if dims==(4,) and lam>.9 and g==1. else best<-.5 if dims==(4,) and (g==2. or not q) else True); out.append(f"g={g}{'' if q else ' NONCOV'}: {best:.4f}")
        print(f"dims={dims} lam={lam}: "+"  ".join(out)+(""if mem() else ""),flush=True)
print("(2) Lemma 5.3: r_min/sum|v|^2, chain of V blocks, lam and tau fixed, |v|<=v0",flush=True)
def lem2(V,lam,tau,v0,trials,U=2.):
    bo=[(i,i+1,1) for i in range(V-1)]; s=Ring(V,bo,U,lam); best=0; cs=[sp.csr_matrix(q) for q in s.c]; Is=sp.identity(4**V,format='csr')
    for tr in range(trials):
        A=rng.uniform(-np.pi,np.pi,len(bo)); w,u=np.linalg.eigh(s.H(A)); ex=lambda t:(u*np.exp(t*w))@u.conj().T
        v=v0*(np.exp(2j*np.pi*rng.random(V))*(rng.random(V) if tr%2 else 1.)); mid=ex(-2*tau); N=np.zeros(mid.shape,complex); X=N.copy()
        for S in itertools.product((0,1,2,3),repeat=V):   # bit0: P word a_dn(tau)a_up(-tau); bit1: P* word a_up^*(tau)a_dn^*(-tau)
            seq=[]; cf=1.
            for B,k in enumerate(S):
                if k&1: cf*=np.conj(v[B]); seq+=[(1,2*B+1,0),(0,2*B,0)]
                if k&2: cf*=v[B]; seq+=[(1,2*B,1),(0,2*B+1,1)]
            inv=sum(1 for i in range(len(seq)) for j in range(i+1,len(seq)) if seq[i][0]<seq[j][0]); cf*=(-1)**inv
            L=Is; R=Is
            for t,i,d in seq:
                O=cs[i].T.tocsr() if d else cs[i]
                if t: L=L@O
                else: R=R@O
            # sparse signed permutations: L[r,cl]=sl , R[rr,c]=sr
            L.eliminate_zeros(); R.eliminate_zeros(); L=L.tocoo(); R=R.tocoo(); r,cl,rr,c=L.row,L.col,R.row,R.col
            if len(r)==0 or len(rr)==0: continue
            Y=cf*mid[np.ix_(cl,rr)]*np.outer(L.data,R.data); N[np.ix_(r,c)]+=Y
            if len(seq)==2: X[np.ix_(r,c)]+=Y
        e=ex(tau); N=e@N@e; X=e@X@e; assert np.allclose(N,N.conj().T) and np.allclose(X,X.conj().T)
        a,b=np.linalg.eigh(X); q=(b*np.exp(-a/2))@b.conj().T; m=np.linalg.eigvalsh(q@N@q)[0]; best=max(best,-np.log(m)/(abs(v)**2).sum() if m>0 else 1e9)
    return best
for lam,tau,v0 in ((.5,.15,.05),(.5,.15,.3),(.1,1.,.05),(.05,1.,.05)):
    a=[lem2(V,lam,tau,v0,8 if V<5 else 1) for V in (1,2,3,4,5)]; mem(); ok=ok and max(a)<3 and a[4]<1.2*max(a[1:4])
    print(f"lam={lam} tau={tau} |v|<={v0}: "+"  ".join(f"V={V}: {x:.4f}" for V,x in enumerate(a,1)),flush=True)
print("(3) pointer identity",flush=True)
V,bo=lattice((4,)); s=Ring(V,bo,2.,.3); A=rng.normal(size=4)*.2; Dm=np.zeros((4,4),complex)
for k,((B,Bp,_),a) in enumerate(zip(bo,A)): Dm[k,B]+=1; Dm[k,Bp]-=np.exp(1j*a)
l,u=np.linalg.eigh(Dm.conj().T@Dm); D=[sum(np.conj(u[B,j])*s.P[B] for B in range(4)) for j in range(4)]; H=s.H(A)
herm=[]; 
for j in range(4): herm+=[(D[j]+D[j].conj().T)/2,(D[j]-D[j].conj().T)/2j]
p=rng.normal(size=8); G=sum(a*b for a,b in zip(p,herm)); a=3; e=1e-5
dU=(expm(-1j*(G+e*herm[a]))-expm(-1j*(G-e*herm[a])))/(2*e); w,z=np.linalg.eigh(G); M=z.conj().T@herm[a]@z; d=1j*(w[:,None]-w[None,:]); K=np.where(abs(d)<1e-12,1,(np.exp(d)-1)/np.where(abs(d)<1e-12,1,d)); Dt=z@(M*K)@z.conj().T
e1,e2=abs(1j*expm(1j*G)@dU-Dt).max(),(abs(sum(np.conj((Dm@u[:,1])[k])*(s.P[B]-np.exp(1j*a)*s.P[Bp]) for k,((B,Bp,_),a) in enumerate(zip(bo,A)))-l[1]*D[1]).max()); print("pointer identity holds:",e1<1e-8,"; lattice identity holds:",e2<1e-10); ok=ok and e1<1e-8 and e2<1e-10
mx=[0,0]
for _ in range(20):
    p=rng.normal(size=8); G=sum(a*b for a,b in zip(p,herm)); y=rng.normal(size=256)+1j*rng.normal(size=256); y/=np.linalg.norm(y); cm=lambda a,b:a@b-b@a
    mx[0]=max(mx[0],sum(np.linalg.norm(cm(G,D[j])@y)**2 for j in range(4))/(sum(np.linalg.norm(cm(G,s.P[B])@y)**2 for B in range(4))+1e-300)); mx[1]=max(mx[1],np.linalg.norm(cm(G,cm(G,H)),2)/(p@p))
print(f"Bessel ratio (all modes: 1) {mx[0]:.6f}; |[G,[G,H]]|/|p|^2 max {mx[1]:.3f}")
ok=ok and mx[0]<=1+1e-9; print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
