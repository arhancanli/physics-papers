"""Numerical tests, not part of the proof (floating point, about one minute).
(a) Lemma 4.4 mode by mode for 3000 random momenta, with a control in which Theta is doubled;
(b) the numbers a_nu, a_N of exchanges in the proof of Lemma 4.5, for 20000 random closed walks;
(c) Lemma 8.1 against the exact time evolution of three coupled rotors with |n| <= 5."""
import numpy as np, itertools, scipy.linalg as sl
rng=np.random.default_rng(3)
s,sp,T1,T0=.025,.4,.4,.075
def modes(kap):                       # complex lattice derivative symbols kap[0..3]; dual picture: 1-forms y -> F=curl y
    pl=list(itertools.combinations(range(4),2)); D=np.zeros((6,4),complex)
    for r,(m,n) in enumerate(pl): D[r,n]+=kap[m]; D[r,m]-=kap[n]
    W=np.diag([sp if m==0 else s for m,n in pl]); return D,W
def worst(T0,T1,N=3000):
    w=9
    for _ in range(N):
        th=rng.uniform(-np.pi,np.pi,4)*rng.choice([1,.1,.01,0],4); th[rng.integers(4)]=np.pi*rng.choice([1,.9]); kap=np.exp(1j*th)-1
        D,W=modes(kap); u,sv,_=np.linalg.svd(D); E=u[:,:int((sv>1e-9).sum())]     # range of curl = admissible n
        C=E@np.linalg.inv(E.conj().T@W@E)@E.conj().T; M=D@np.diag([T0,T1,T1,T1])@D.conj().T   # delta^* side: dm=D^* m
        w=min(w,np.linalg.eigvalsh(E.conj().T@(C-M)@E).min())
    return w
print("(a) min eigenvalue of G - d*Theta d: %.2e (>=0 up to rounding); control, Theta doubled: %.3f (<0)"%(worst(T0,T1),worst(2*T0,2*T1)))
bad=0
for _ in range(20000):                # random closed walks: exchanges needed to sort by axis, best of independent choices
    l=2*rng.integers(2,9); ax=rng.integers(0,4,l//2); st=np.r_[ax,ax]; rng.shuffle(st)
    sp_=st[st>0]; l1=len(sp_); l0=l-l1
    inv=sum(1 for i in range(l1) for j in range(i) if sp_[j]>sp_[i]); tot=sum(1 for i in range(l1) for j in range(i) if sp_[j]!=sp_[i])
    t=[i for i in range(l) if st[i]==0]; before=sum(1 for i in t for j in range(l) if st[j]>0 and j<i)
    bad+= (min(inv,tot-inv)>(l1*l1//3)//2) or (min(before,l0*l1-before)>l0*l1//2)
print("(b) loops needing more exchanges than the stated area bound: %d of 20000"%bad)
# (c) three rotors, H = V sum (Q)^2 + U/2 n^2 - K cos(p1-p2+p3) - J sum cos p; matrices of the majorant for this system
def test(V,U,K,J,N=5):
    d=2*N+1; n=np.diag(np.arange(-N,N+1.)); S=np.diag(np.ones(d-1),1); I=np.eye(d)
    op=lambda a,i:np.kron(np.kron(a if i==0 else I,a if i==1 else I),a if i==2 else I)
    n_=[op(n,i) for i in range(3)]; e=[op(S,i) for i in range(3)]
    Q1=n_[0]-n_[1]; Q2=n_[1]-n_[2]; E=e[0]@e[1].T@e[2]
    H=V*(Q1@Q1+Q2@Q2)+U/2*sum(x@x for x in n_)-K*(E+E.T)/2-J*sum(x+x.T for x in e)/2
    w,v=np.linalg.eigh(H); psi=v[:,0]; Mm=np.array([[1,1,0],[1,2,1],[0,1,1.]]); a=U*np.eye(3)+2*V*Mm; b=K*np.ones((3,3))+J*np.eye(3)
    r=0
    for t in np.linspace(.05,1.5,16):
        Ut=lambda x:v@(np.exp(1j*w*t)*(v.T@x))
        gen=np.block([[np.zeros((3,3)),b],[a,np.zeros((3,3))]]); maj=sl.expm(gen*t)[:3,3:]     # F(t) from G(0)=1
        for i in range(3):
            for j in range(3):
                Ub=lambda x:v@(np.exp(-1j*w*t)*(v.T@x)); nt=lambda x:Ut(n_[i]@Ub(x))
                c=np.vdot(psi,nt(n_[j]@psi))-np.vdot(psi,n_[j]@nt(psi)); r=max(r,abs(c)/maj[i,j])
    return r
print("(c) |<[n_i(t),n_j]>| / majorant, max over t<=1.5, i,j:"," ".join("%.3f"%test(*p) for p in ((1,.2,1,.3),(5,.05,1,.5),(.2,1,2,1),(20,.1,1,1))),"(<=1)")
print("RESULT inequalities: done")
