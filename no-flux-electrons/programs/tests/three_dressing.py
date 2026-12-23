# Third set: sharp test of Section 6 Steps 2-4 on TWO five-orbital blocks (exact, 20 modes), own code.
# psi = ground state of H = k_1+k_2+lam T ; dressed state psi~ = e^{-lam W}psi (W = y-y*, y=-k_b^{-1}T P_b, rank 8, exact exponential).
# rate = <G H~>_{psi~} for Lam_1=Lam_2=1, Dm_12=0, G X = -(1/4) sum_x([S-,[S+,X]]+[S+,[S-,X]]).
# Claimed: rate = (lam^2 J_0/2)(<S+S- + h.c.> - 4 Dl <S3S3>)(1+O(lam)), for this bond = (lam^2 J_0/2)(1+Dl).  Control: undressed spins.
import numpy as np, itertools, resource
from scipy.sparse.linalg import LinearOperator, eigsh
M=10
confs={n:[sum(1<<i for i in c) for c in itertools.combinations(range(M),n)] for n in range(M+1)}
idx={n:{c:k for k,c in enumerate(confs[n])} for n in confs}
sg=lambda i,j:{0:0,1:1,4:1,2:-1,3:-1}[(i-j)%5]
def hop(A,n):   # sum A_ij c*_i c_j on n particles, one spin
    D=len(confs[n]);R=np.zeros((D,D))
    for k,c in enumerate(confs[n]):
        for j in range(M):
            if not c>>j&1: continue
            s1=(-1)**bin(c&((1<<j)-1)).count("1"); c1=c^(1<<j)
            for i in range(M):
                if A[i,j]==0 or c1>>i&1: continue
                R[idx[n][c1|1<<i],k]+=A[i,j]*s1*(-1)**bin(c1&((1<<i)-1)).count("1")
    return R
Ab=np.zeros((M,M));At=np.zeros((M,M))
for i in range(5):
    for j in range(5):
        Ab[i,j]=Ab[5+i,5+j]=sg(i,j); At[i,5+j]=At[5+i,j]=1.
class Sec:
    def __init__(s,n,t,U):
        s.n=n; s.K=-t*hop(Ab,n); s.T=-hop(At,n); cs=confs[n]
        pc=np.array([[bin(a&b).count("1") for b in cs] for a in cs]); u=np.array([bin(a).count("1") for a in cs])
        # -U sum (nu-1/2)(nd-1/2) = -U( docc - (Nu+Nd)/2 + M/4 )
        s.d=-U*(pc-n+M/4)
    def k(s,X): return s.K@X+X@s.K.T+s.d*X
    def Tb(s,X): return s.T@X+X@s.T.T
def block(n,t,U):   # f on 5 orbitals with (n,n)
    c5=[sum(1<<i for i in c) for c in itertools.combinations(range(5),n)]; ix={c:k for k,c in enumerate(c5)}
    D=len(c5);R=np.zeros((D,D))
    for k,c in enumerate(c5):
        for j in range(5):
            if not c>>j&1: continue
            s1=(-1)**bin(c&((1<<j)-1)).count("1"); c1=c^(1<<j)
            for i in range(5):
                if i==j or c1>>i&1: continue
                R[ix[c1|1<<i],k]+=-t*sg(i,j)*s1*(-1)**bin(c1&((1<<i)-1)).count("1")
    pc=np.array([[bin(a&b).count("1") for b in c5] for a in c5])
    H=np.kron(R,np.eye(D))+np.kron(np.eye(D),R)+np.diag((-U*(pc-n+5/4)).ravel())
    w,v=np.linalg.eigh(H); v=v[:,0]; v=v*np.sign(v[np.abs(v).argmax()]); return w[0],v.reshape(D,D),c5
def cg(f,b,tol=1e-13):
    x=np.zeros_like(b);r=b.copy();p=r.copy();rs=(r*r).sum();r0=rs
    for _ in range(2000):
        if rs<tol**2*max(r0,1e-300): break
        q=f(p);a=rs/(p*q).sum();x+=a*p;r-=a*q;rn=(r*r).sum();p=r+rn/rs*p;rs=rn
    return x
def go(t,U,lams,J0U,Dl):
    S={n:Sec(n,t,U) for n in (4,5,6)}
    e2,f2,c2=block(2,t,U); e3,f3,c3=block(3,t,U); E0=2*e3; assert abs(e2-e3)<1e-9*U
    F={-1:(2,f2,c2),1:(3,f3,c3)}
    def prod(a,b):  # f_a on block 1 (orbitals 0-4), f_b on block 2 ; sign of reordering up/down strings is + for even-even per block pairs, checked by k f f=E0 f f
        na,fa,ca=F[a];nb,fb,cb=F[b];n=na+nb;X=np.zeros((len(confs[n]),)*2)
        # operator order: up strings then down strings; block1 fermions of spin dn pass block2 up: sign (-1)^{na*nb}: global, irrelevant for one product but fixed here
        sgn=(-1)**(na*nb)
        r=np.array([[idx[n][p|(q<<5)] for q in cb] for p in ca])
        for i in range(len(ca)):
            for j in range(len(ca)):
                X[np.ix_(r[i],r[j])]=sgn*fa[i,j]*fb
        return X
    base={(a,b):prod(a,b) for a in(1,-1) for b in(1,-1)}
    sec=lambda a,b:{2:6,0:5,-2:4}[a+b]
    for (a,b),X in base.items():
        s=S[sec(a,b)]; assert np.abs(s.k(X)-E0*X).max()<1e-9*U
    kb=lambda n:(lambda X:S[n].k(X)-E0*X)
    y={ab:-cg(kb(sec(*ab)),S[sec(*ab)].Tb(X)) for ab,X in base.items()}
    # second order bond operator from y : <ab|T|y cd>
    h=np.array([[ (base[p]*S[5].Tb(y[q])).sum() for q in((1,-1),(-1,1))] for p in((1,-1),(-1,1))])
    J0=-2*h[0,1]; dpp=(base[1,1]*S[6].Tb(y[1,1])).sum(); dmm=(base[-1,-1]*S[4].Tb(y[-1,-1])).sum(); D=(dpp+dmm-h[0,0]-h[1,1])/J0
    print(f"U/t={U/t}: J0*U={J0*U:.4f} Dl={D:.5f} (three_block: {J0U}, {Dl}); c0={(dpp+dmm+h[0,0]+h[1,1])/4*U:.3f}/U",flush=True)
    def expW(lam,X,n):  # e^{lam W}X in sector n, W = sum |y_ab><ab| - |ab><y_ab|
        ks=[ab for ab in base if sec(*ab)==n]; B=np.array([base[a].ravel() for a in ks]+[y[a].ravel() for a in ks]).T
        q,r=np.linalg.qr(B); m=len(ks); w=np.zeros((2*m,2*m)); w=r[:,m:]@r[:,:m].T-r[:,:m]@r[:,m:].T
        from scipy.linalg import expm
        c=q.T@X.ravel(); return X+(q@((expm(lam*w)-np.eye(2*m))@c)).reshape(X.shape)
    # spins on block x: S-_1 = sum_b |-,b'><+,b'| over ALL states of the other block -> act on tensor: use partial contraction
    # state X[u,d], u=(u1,u2), d=(d1,d2). (S-_1 X): amplitude g(rest)=<f_+|X>_1 ; then f_- (x) g
    masks={}
    def cmap(n,na):  # list of (row index in confs[n]) for block1 string p (na particles) and block2 string q
        nb=n-na
        if nb<0 or nb>5: return None
        ca=[sum(1<<i for i in c) for c in itertools.combinations(range(5),na)]; cb=[sum(1<<i for i in c) for c in itertools.combinations(range(5),nb)]
        return np.array([[idx[n][p|(q<<5)] for q in cb] for p in ca])
    def Sop(X,n,x,frm,to):  # apply |f_to><f_frm| on block x ; both have equal up/down numbers, even: signs: reorder sign (-1)^{n1dn*n2up}
        nf,ff,_=F[frm]; nt,ft,_=F[to]; m=n-nf+nt; Y=np.zeros((len(confs[m]),)*2)
        ro=n-nf
        if x==1: rf=cmap(n,nf); rt=cmap(m,nt)
        else: rf=cmap(n,ro).T; rt=cmap(m,ro).T
        # other block has ro up and ro down ; sign for x=1: (-1)^{n1dn n2up}; x=2: (-1)^{n1dn n2up}
        s=(-1)**(nf*ro)*(-1)**(nt*ro)
        g=np.zeros((rf.shape[1],)*2)
        for i in range(rf.shape[0]):
            for j in range(rf.shape[0]): g+=ff[i,j]*X[np.ix_(rf[i],rf[j])]
        for i in range(rt.shape[0]):
            for j in range(rt.shape[0]): Y[np.ix_(rt[i],rt[j])]+=s*ft[i,j]*g
        return Y,m
    # note: other block may also have unequal up/down numbers when total is (n,n)?  block x in f (balanced) -> other balanced. OK
    x0=(base[1,-1]+base[-1,1]).ravel()/2**.5
    for lam in lams:
        s5=S[5]; N=len(confs[5]); op=LinearOperator((N*N,)*2,matvec=lambda v:(kb(5)(v.reshape(N,N))+lam*s5.Tb(v.reshape(N,N))).ravel(),dtype=float)
        w,v=eigsh(op,k=1,which="SA",v0=x0,tol=1e-13,ncv=30); psi=v[:,0].reshape(N,N); E=w[0]
        H=lambda X,n:kb(n)(X)+lam*S[n].Tb(X)
        def rate(dressed):
            l=lam if dressed else 0.
            Ht=lambda X,n: expW(-l,H(expW(l,X,n),n),n) if l else H(X,n)
            p=expW(-l,psi,5) if l else psi; Hp=Ht(p,5); tot=0.; q=[]
            for x in(1,2):
                Sm,nm=Sop(p,5,x,1,-1); Sp,np_=Sop(p,5,x,-1,1)   # S- p , S+ p
                SpSm,_=Sop(Sm,nm,x,-1,1); SmSp,_=Sop(Sp,np_,x,1,-1); Px=SpSm+SmSp
                # [S-,[S+,H]]+[S+,[S-,H]] = {S-S+ + S+S-, H} - 2 S- H S+ - 2 S+ H S-
                dd=2*(Px*Hp).sum()-2*(Sp*Ht(Sp,np_)).sum()-2*(Sm*Ht(Sm,nm)).sum()
                tot+=-dd/4; q.append(1-(p*Px).sum())
            return tot,q
        r1,q1=rate(True); r0,q0=rate(False); un=lam**2*J0/2
        print(f"  lam/t={lam/t:.3f}: E/(lam^2 J0/2)={E/un:.5f}  dressed rate/(lam^2J0/2)={r1/un:.5f} (claimed limit 1+Dl={1+D:.5f})  bare rate/(..)={r0/un:.4f}   <Q_x>/lam^2 bare {q0[0]/lam**2:.4f}, dressed/lam^2 {q1[0]/lam**2:.2e}  norm check {(psi**2).sum():.6f}",flush=True)
go(1.,20.,(.16,.08,.04,.02),43.2038,0.23188)
go(1.,40.,(.16,.08,.04,.02),37.5805,0.13882)
print("RESULT done MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
