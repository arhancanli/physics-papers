# Tests with small matrices (floating point; below 60 MB). (1) two sites, exact diagonalisation: comparison with static phonons (Lemma 4, Section 9), without the source h;
# (2) connected amplitudes: bound (9) of the paper on random time-dependent fields with up to four sites (Q = all sites).
import numpy as np, itertools, resource
rng=np.random.default_rng(1)
# ---------- (1) two sites, relative phonon only; total mode integrated exactly (N conserved)
I2=np.eye(2); sz=np.diag([1.,-1.]); lo=np.array([[0,1.],[0,0]])
def ops(n):
    r=[]
    for i in range(n):
        m=np.eye(1)
        for j in range(n): m=np.kron(m, sz if j<i else (lo if j==i else I2))
        r.append(m)
    return r
c=ops(4) # 1up 1dn 2up 2dn
n=[a.T@a for a in c]; N=sum(n); d1=c[1]@c[0]; d2=c[3]@c[2]; A=d1+d2; AA=A.T@A
K=-(c[0].T@c[2]+c[1].T@c[3]); K=K+K.T
nr=(n[0]+n[1]-n[2]-n[3])/np.sqrt(2)      # couples to relative coordinate
Ntot=np.diag(N)
def two(t,U,W,T,g,Nph=44):
    b=1/T; G=np.sqrt(U*W/2); a=np.diag(np.sqrt(np.arange(1,Nph)),1)
    # phonon H = W a+a ; coupling G (a+a+) nr ; centre mode: exact shift -(U/2)(N-2)^2/2 
    H=np.kron(t*K-U/2*np.diag((Ntot-2)**2/2)-(g/2)*AA, np.eye(Nph))+np.kron(np.eye(16),W*np.diag(np.arange(Nph)))+G*np.kron(nr,a+a.T)
    e,v=np.linalg.eigh(H); w=np.exp(-b*(e-e[0])); Z=w.sum(); 
    lZ=np.log(Z)-b*e[0]+2*np.log(1-np.exp(-b*W))-np.log(1-np.exp(-b*W)) # relative to free oscillators (centre mode free part cancels)
    occ=(v**2)@w/Z
    op=np.kron(AA,np.eye(Nph)); ell=np.einsum('ij,j,ij->',op@v,w,v)/Z/4
    return lZ,ell
def cl(t,U,T,g):  # classical: static relative field s with variance U T (per normal mode)
    b=1/T; x,wq=np.polynomial.hermite_e.hermegauss(80); wq=wq/wq.sum(); L=[]
    for xx in x:
        H=t*K-U/2*np.diag((Ntot-2)**2/2)-(g/2)*AA+np.sqrt(U*T)*xx*nr
        e=np.linalg.eigvalsh(H); L.append(np.log(np.exp(-b*(e-e[0])).sum())-b*e[0])
    L=np.array(L); m=(L+np.log(wq)).max(); return m+np.log(np.exp(L+np.log(wq)-m).sum())
ok=True
print("two sites:  t U W T | lnZq-lnZcl (>=0) | bound 2 ln(sinh x/x) | same with g=4T | l")
for (t,U,W,T) in [(1,2,1,.5),(1,4,1,1),(1,1,.5,.25),(1,6,2,1),(.3,4,1,.4),(1,3,3,1.)]:
    x=W/(2*T); ub=2*np.log(np.sinh(x)/x)
    q0,l0=two(t,U,W,T,0); c0=cl(t,U,T,0); q1,l1=two(t,U,W,T,4*T); c1=cl(t,U,T,4*T)
    ok=ok and -1e-6<=q0-c0<=ub+1e-6 and -1e-6<=q1-c1<=ub+1e-6
    print("%.2f %.2f %.2f %.2f | %.5f | %.5f | %.5f | l=%.4f"%(t,U,W,T,q0-c0,ub,q1-c1,l0), "OK" if -1e-6<=q0-c0<=ub+1e-6 and -1e-6<=q1-c1<=ub+1e-6 else "FAIL")
# ---------- (2) connected amplitude, one-spin traces with random time-dependent fields
def zeta(S,a,t,eps,ins=None):
    k=a.shape[1]; m=len(S); U=np.eye(m); tt=t[np.ix_(S,S)]; ee,vv=np.linalg.eigh(tt); h=(vv*np.exp(eps*ee))@vv.T
    for j in range(k): U=(np.exp(-eps*a[S,j])[:,None])*(h@U)
    D=np.linalg.det(np.eye(m)+U)*np.exp(.5*eps*a[S].sum())
    if ins is None: return D
    rho=np.linalg.solve(np.eye(m)+U,U) # <c+_y c_x>
    return D*rho[S.index(ins[0]),S.index(ins[1])]
worst=0; cnt=0
for tr in range(4000):
    beta=rng.choice([.5,1,3,8]); k=40; eps=beta/k; V=4; amp=rng.choice([.3,1,3])/max(1,beta/3)
    s=rng.normal(size=(V,1))*amp; f=np.cumsum(rng.normal(size=(V,k)),1)*np.sqrt(eps)*amp; f-=f.mean(1,keepdims=True); a=s+f
    t=rng.normal(size=(V,V))*rng.choice([.05,.3,1]); t=(t+t.T)/2; np.fill_diagonal(t,0)
    F=lambda S: zeta(S,a,t,eps,(0,1))**2; Z=lambda S: zeta(S,a,t,eps)**2 if S else 1.
    KA={}; KA[(0,1)]=F([0,1])
    for b in (2,3): KA[(0,1,b)]=F([0,1,b])-KA[(0,1)]*Z([b])
    KA[(0,1,2,3)]=F([0,1,2,3])-KA[(0,1)]*Z([2,3])-KA[(0,1,2)]*Z([3])-KA[(0,1,3)]*Z([2])
    zh=(2*np.cosh(.5*eps*np.abs(a).sum(1)))**2; w=4*beta*np.abs(t)
    for S,val in KA.items():
        S=list(S); L=np.diag(w[np.ix_(S,S)].sum(1))-w[np.ix_(S,S)]; trees=np.linalg.det(L[1:,1:])
        bd=np.prod(zh[S])*np.exp(w[np.ix_(S,S)].sum()/2)*trees
        cnt+=1; worst=max(worst,abs(val)/bd)
print("connected amplitudes: %d checks, largest |K|/bound = %.3e"%(cnt,worst))
print("RESULT two_sites:", "PASS" if worst<=1 and ok else "FAIL")
print("RSS MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
