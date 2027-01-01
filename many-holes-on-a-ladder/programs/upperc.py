"""PROGRAM C for the upper bound: the matrix product state is rounded to integers (times 2^-20, strings of sites) and its energy, its density on the
end rungs and its numbers of electrons are computed as exact rational numbers; then a lower bound e_low for the energy per rung e of the ladder
without holes: ring of 10 rungs, positive matrix W with G(W) >= mu W, both checked exactly.  c = (E - J_l/4 sum_i n_i n'_i - l e_low)/(number of holes).
usage: upperc.py state.npz [more states] [--wrong]     (--wrong: control, e_low is raised by 1e-4 and must be refused)"""
import numpy as np, sys, resource, time, scipy.sparse as sp, scipy.sparse.linalg as sl
from fractions import Fraction as Fr

from flint import fmpz_mat
from checkc import psd
BITS=20; LOC=[(a,c) for a in range(3) for c in range(3)]; EL=lambda a:int(a>0)
r=2**-.5;U=np.zeros((9,9))
for c,e in enumerate([[(0,1)],[(3,r),(1,r)],[(6,r),(2,r)],[(3,r),(1,-r)],[(6,r),(2,-r)],[(5,r),(7,-r)],[(4,1)],[(5,r),(7,r)],[(8,1)]]):
    for a,v in e: U[a,c]=v
def op(f):
    """operator on one rung from a function (a,c) -> list of ((a',c'),value)"""
    o={}
    for s,(a,c) in enumerate(LOC):
        for t,v in f(a,c): o[LOC.index(t),s]=o.get((LOC.index(t),s),0)+v
    return {k:v for k,v in o.items() if v}
def rungop(tr,J):
    def f(a,c):
        o=[]
        if (a==0)!=(c==0): o.append(((c,a),-400*tr))
        if a and c and a!=c: o+=[((a,c),-200*J),((c,a),200*J)]
        return o
    o=op(f); assert all(v.denominator==1 for v in o.values()); return {k:int(v) for k,v in o.items()}
def bonds(t,J):
    """400 * (leg hopping + leg exchange) between two rungs = sum coef * left * right; a term and its transpose have the same mean"""
    R=[]
    for l in (0,1):
        put=lambda a,c,v:(v,c) if l==0 else (a,v); at=lambda a,c:(a,c)[l]
        for s in (1,2):
            R.append((-800*t,op(lambda a,c:[(put(a,c,s),(-1)**EL(c) if l==0 else 1)] if at(a,c)==0 else []),op(lambda a,c:[(put(a,c,0),1 if l==0 else (-1)**EL(a))] if at(a,c)==s else [])))
        sg=op(lambda a,c:[((a,c),{0:0,1:1,2:-1}[at(a,c)])]); n=op(lambda a,c:[((a,c),EL(at(a,c)))])
        R+=[(100*J,sg,sg),(-100*J,n,n),(400*J,op(lambda a,c:[(put(a,c,1),1)] if at(a,c)==2 else []),op(lambda a,c:[(put(a,c,2),1)] if at(a,c)==1 else []))]
    assert all(Fr(x).denominator==1 for x,_,_ in R); return [(int(x),a,b) for x,a,b in R]
ONE={(s,s):1 for s in range(9)}; DENS=[op(lambda a,c:[((a,c),EL((a,c)[l]))]) for l in (0,1)]
def energy(M,t,tr,Jl,Jr):
    """exact: (E, electrons, 2 S^z, densities on the first and on the last rung)"""
    B=[np.rint(np.einsum('xs,asb->axb',U,a.astype(float))*2**BITS).astype(np.int64) for a in M]; q=[(0,0)]
    for a in B:                                                    # definite numbers: every non-zero entry obeys the same count
        new=[None]*a.shape[2]
        for i,x,j in zip(*np.nonzero(a)):
            if q[i] is None: continue
            w=(q[i][0]+sum(map(EL,LOC[x])),q[i][1]+LOC[x].count(1)-LOC[x].count(2)); assert new[j] in (None,w),'not a definite number'; new[j]=w
        q=new
    rung=rungop(tr,Jr); bd=bonds(t,Jl); mat=lambda a:fmpz_mat(a.shape[0],a.shape[1],a.ravel().tolist())
    def sand(o,EA,At,d):
        S=fmpz_mat(d,d)
        for u in {k[0] for k in o}:
            C=None
            for (u_,s),v in o.items():
                if u_==u and EA[s] is not None: C=EA[s]*v if C is None else C+EA[s]*v
            if C is not None and At[u] is not None: S+=At[u]*C
        return S
    N=fmpz_mat(1,1,[1]);H=fmpz_mat(1,1);O=None;F=None
    for i,a in enumerate(B):
        A=[mat(a[:,s,:]) if a[:,s,:].any() else None for s in range(9)]; At=[x.transpose() if x is not None else None for x in A]; d=a.shape[2]; on=lambda E:[E*x if x is not None else None for x in A]
        NA=on(N); H=sand(ONE,on(H),At,d)+sand(rung,NA,At,d)
        if i: 
            for (x,_,o),E in zip(bd,O): H+=sand(o,on(E),At,d)*x
            F=[sand(ONE,on(E),At,d) for E in F]
        else: F=[sand(o,NA,At,d) for o in DENS]
        if i==len(B)-1: last=[sand(o,NA,At,d) for o in DENS]
        O=[sand(o,NA,At,d) for _,o,_ in bd]; N=sand(ONE,NA,At,d)
    n=int(N[0,0]); return Fr(int(H[0,0]),400*n),q[0][0],q[0][1],[Fr(int(x[0,0]),n) for x in F],[Fr(int(x[0,0]),n) for x in last]
def elow(Jl,Jr,wrong=False):
    """mu/10 with G(W) >= mu W, W > 0; G(M) = A M + M A - J_l sum over the four end sites of (S M S + M/4), A = open piece of 5 rungs, 10 spins (bit = site)"""
    n=1024; ix=np.arange(n); s=[1-2*((ix>>i)&1) for i in range(10)]; bd=[(2*i,2*i+1,Jr) for i in range(5)]+[(2*i+a,2*i+2+a,Jl) for i in range(4) for a in (0,1)]; ro=[];co=[];va=[]
    for i,j,J in bd: m=np.nonzero(s[i]!=s[j])[0]; v=int(100*J); assert v==100*J; ro+=[m,m^(1<<i)^(1<<j)];co+=[m,m];va+=[np.full(len(m),-v),np.full(len(m),v)]
    A=sp.csr_matrix((np.concatenate(va),(np.concatenate(ro),np.concatenate(co))),shape=(n,n)); v=int(100*Jl); assert v==100*Jl; same=[(s[i][:,None]==s[i][None,:]) for i in (0,1,8,9)]; Af=A.astype(float)
    def G(M):                                                      # 200 G, for floats and for integers; S^y M S^y = -(iS^y) M (iS^y)
        X=Af if M.dtype==float else A; o=X@M+(X@M.T).T
        for i,z in zip((0,1,8,9),same): f=ix^(1<<i); o-=v*z*(M[f][:,f]+M)
        return o
    w,u=sl.eigsh(sl.LinearOperator((n*n,n*n),matvec=lambda x:G(x.reshape(n,n)).ravel(),dtype=float),1,which='SA',ncv=6,tol=1e-7,maxiter=400,v0=np.eye(n).ravel()); psi=u[:,0].reshape(n,n); psi=(psi+psi.T)/2; psi*=np.sign(np.trace(psi)); del u
    g=4e-3; mu=w[0]-g; m=int(np.floor(mu/200*2**22)); mu=200*m/2**22; W=psi*np.trace(psi)/g; R=np.eye(n)-(G(W)-mu*W); R=(R+R.T)/2; P=R.copy(); rr=(R*R).sum()
    for it in range(300):                                          # conjugate gradients for (G - mu) W = 1
        Y=G(P)-mu*P; a=rr/(P*Y).sum(); W+=a*P; R-=a*Y; x=(R*R).sum()
        if x<1e-6: break
        P=R+x/rr*P; rr=x
    del R,P,Y,psi; W=(W+W.T)/2; W/=abs(W).max(); W1=np.rint(W*2**24).astype(np.int64); W2=np.rint((W-W1/2**24)*2**46).astype(np.int64)
    del W
    if wrong: m+=int(2**22*1e-3)
    G1=G(W1)*2**22-200*m*W1; G2=G(W2)*2**22-200*m*W2; sz=sum(s); ok=True        # W = W1/2^24 + W2/2^46; 200*2^22 (G(W) - mu W)
    for z in np.unique(sz): 
        I=np.nonzero(sz==z)[0]; J=np.ix_(I,I); rest=np.nonzero(sz!=z)[0]; assert not W1[np.ix_(I,rest)].any() and not W2[np.ix_(I,rest)].any()
        for a,b_ in ((W1,W2),(G1,G2)): ok&=psd([(2**22,a[J]),(1,b_[J])],2**46)[0]
    return Fr(m,2**22*10),w[0]/2000,ok
if __name__=='__main__':
    wrong='--wrong' in sys.argv; memo={}
    for fn in [a for a in sys.argv[1:] if a!='--wrong']:
        t0=time.time(); z=np.load(fn,allow_pickle=False); par=[Fr(repr(float(v))) for v in z['par']]; t,tr,Jl,Jr=par; L=sum(n[0]=='a' for n in z.files)
        if (Jl,Jr) not in memo: memo[Jl,Jr]=elow(Jl,Jr,wrong); print('J_l %s J_r %s: e_low = %.8f (ring of 10 rungs about %.8f), proved: %s, %.0f s'%(Jl,Jr,*memo[Jl,Jr],time.time()-t0),flush=True)
        el,_,ok=memo[Jl,Jr]; E,ne,sz,f,la=energy([z['a%03d'%i] for i in range(L)],t,tr,Jl,Jr); nh=2*L-ne; cut=Jl/4*sum(a*b for a,b in zip(f,la)); c=(E-cut-L*el)/nh; up=Fr(-((-c*10**7).__floor__()),10**7)
        assert ne%2==0 and up>=c
        print('%s t_r %s: %d rungs, %d holes, 2S^z = %d, doping %s, E = %.8f, cut %.6f, c <= %.7f (exact rational, rounded up) %.0f s peak %.0f MB'%(fn.split('/')[-1],tr,L,nh,sz,Fr(nh,2*L),E,cut,up,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576)); print('RESULT C','PASSED' if ok else 'REFUSED',flush=True)
