"""Test 1a. Theorem 4.1 (twisted Gaussian domination, discrete time) on a torus of two blocks with one orbital and two spins.
Searches the largest value of R = ln(|T_A[exp K_h]|/Z(0)) / (|w|^2 |h|^2 / 4). Theorem: R <= 1.
Control: the same with the difference P_B - P_B' instead of the covariant one; there R must exceed 1.   usage: python3 test1a_domination.py [seed]"""
import numpy as np, itertools, sys
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 1)
def fermions(n):
    a=np.array([[0,1],[0,0]],float); z=np.diag([1.,-1.]); I=np.eye(2); out=[]
    for i in range(n):
        m=np.array([[1.]])
        for j in range(n): m=np.kron(m, z if j<i else a if j==i else I)
        out.append(m)
    return out
def torus(dims):
    blocks=list(itertools.product(*[range(l) for l in dims])); idx={b:i for i,b in enumerate(blocks)}
    bonds=[]
    for b in blocks:
        for mu,l in enumerate(dims):
            nb=list(b); nb[mu]=(b[mu]+1)%l
            s=(-1)**sum(b[:mu])*((-1)**(l//2-1) if b[mu]==l-1 else 1)
            bonds.append((idx[b],idx[tuple(nb)],s))
    eps=[(-1)**sum(b) for b in blocks]
    return len(blocks),bonds,eps
def pf_exp(c,n):
    """coefficients of exp(sum_{k>l} c[k,l] x_k x_l) as {sorted-descending subset: coeff} (Grassmann)"""
    res={():1.0+0j}
    for k in range(n):
        for l in range(k):
            if c[k,l]==0: continue
            new=dict(res)
            for S,v in res.items():
                if k in S or l in S: continue
                T=(k,l)+S; perm=sorted(T,reverse=True)
                sg=1
                for i in range(len(T)):
                    for j in range(i+1,len(T)):
                        if T[i]<T[j]: sg=-sg
                new[tuple(perm)]=new.get(tuple(perm),0)+sg*v*c[k,l]
            res=new
    return res

from scipy.optimize import minimize
def make(dims):
    V,bonds,eps=torus(dims); n=4; f=fermions(2*V); dim=2**(2*V); Id=np.eye(dim); c=lambda B,s:f[2*B+s]
    types=[(0,1),(1,1),(0,-1),(1,-1)]
    def letter(k,B):
        s,t=types[k]
        if t==1: return c(B,s).T if eps[B]==1 else c(B,s)
        return c(B,s) if eps[B]==1 else -c(B,s).T
    LT=[[letter(k,B) for B in range(V)] for k in range(n)]
    nb=len(bonds)
    def val(x,cov=True,back=False):
        i=0; g=np.exp(np.clip(x[:4],-4,1)); al=x[4:4+24].reshape(4,6); wp,wm=x[28],x[29]; A=x[30:30+nb]; h=x[30+nb:30+2*nb]+1j*x[30+2*nb:30+3*nb]
        G=[]
        for k in range(n):
            M=Id
            for B in range(V):
                nu=c(B,0).T@c(B,0); nd=c(B,1).T@c(B,1); D=c(B,1)@c(B,0)
                if eps[B]==-1: nu=Id-nu; nd=Id-nd; D=D.T
                a=al[k]; M=M@(a[0]*Id+a[1]*nu+a[2]*nd+a[3]*nu@nd+a[4]*D+a[5]*D.T)
            G.append(M)
        w={(1,0):wp,(3,2):wm}; w2=2*(g[1]*g[0]*wp**2+g[3]*g[2]*wm**2)
        def T(A,h):
            up=np.zeros(V,complex)
            for (B,Bp,s),a,hb in zip(bonds,A,h): up[B]+=hb; up[Bp]-=hb*np.exp(-1j*(a if cov else 0))
            tot=0; M0=[]
            for k in range(n):
                t=types[k][1]; W=Id.astype(complex)
                for (B,Bp,s),a in zip(bonds,A):
                    e,o,ph=(B,Bp,a) if eps[B]==1 else (Bp,B,-a)
                    W=W@(Id+g[k]*s*np.exp(1j*t*ph/2)*LT[k][e]@LT[k][o])
                M0.append(W@G[k])
            # exp of the words: letters k=1,0 (type +) and 3,2 (type -)
            co=lambda B,kl:eps[B]*g[kl[0]]*g[kl[1]]*w[kl]*(np.conj(up[B]) if ((kl==(3,2))==(eps[B]==1)) else up[B])
            for S1 in itertools.product((0,1),repeat=V):
                for S2 in itertools.product((0,1),repeat=V):
                    cf=1; seq=[]
                    for B in range(V):
                        if S2[B]: cf*=co(B,(3,2)); seq+=[(3,B),(2,B)]
                        if S1[B]: cf*=co(B,(1,0)); seq+=[(1,B),(0,B)]
                    sg=1
                    for i in range(len(seq)):
                        for j in range(i+1,len(seq)):
                            if seq[i][0]<seq[j][0]: sg=-sg
                    M=Id.astype(complex)
                    for k in range(n):
                        M=M0[k]@M
                        for B in reversed([b for kk,b in seq if kk==k]): M=LT[k][B]@M
                    tot+=cf*sg*np.trace(M)
            return tot
        z=T(0*A,0*h).real; e=w2*(abs(h)**2).sum()/4
        if z<1e-12 or e<1e-9: return 0.
        return float(np.log(abs(T(A,h))/z+1e-300)/e)
    return val,30+3*nb
ok=True
for dims,starts,cov in (((2,),8,True),((2,),6,False)):
    val,m=make(dims); best=-9
    for s in range(starts):
        x0=rng.normal(size=m)*.4; x0[4::6][:4]+=1.0
        r=minimize(lambda x:-val(x,cov),x0,method='Powell',options=dict(maxfev=2500)); best=max(best,-r.fun)
    print(f"dims={dims} covariant={cov}: largest R found = {best:.5f}",flush=True); ok=ok and (best<=1+1e-6 if cov else best>1.01)
print("RESULT "+("ok" if ok else "FAILED")); sys.exit(0 if ok else 1)
