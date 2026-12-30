"""ring of 2n rungs = block and its mirror image, total spin 0. State = blocks M_S (f x f), S = spin of the block of n rungs (2n spins).
H(M) = A M + M A^T + J_leg * sum over the 4 cut bonds (P-1)/2. A = H_open - lam*K."""
import numpy as np, sys, time, pickle
from su2lib import *; from pair import *
class Ring:
    def __init__(s,n,Jl):
        s.n=n; s.N=2*n; s.Jl=Jl; s.Ss=spins(2*n); s.f={S:len(paths(2*n,S)) for S in s.Ss}; s.dim=sum(v*v for v in s.f.values())
        s.g={S:{a:ix for a,ix in groups(2*n,S,2*n-1)} for S in s.Ss}
        s.Pi=[{S:cyc(2*n,S,i,2*n-1) for S in s.Ss} for i in (0,1,2*n-2,2*n-1)] if n<7 else None; s.C0={S:cyc(2*n,S,0,2*n-1) for S in s.Ss} if n>=7 else None
    def cen(s,M):  # swap of the last spin with its mirror image
        out={S:np.zeros_like(M[S]) for S in s.Ss}
        for S in s.Ss:
            for a,ia in s.g[S].items():
                for c,ic in s.g[S].items():
                    if a!=c: out[S][np.ix_(ia,ic)]+=M[S][np.ix_(ia,ic)]; continue
                    d=a+1.0
                    if a==0: out[S][np.ix_(ia,ic)]-=M[S][np.ix_(ia,ic)]; continue
                    sg=-1 if S==a+1 else 1; out[S][np.ix_(ia,ic)]+=sg/d*M[S][np.ix_(ia,ic)]
                    So=a-1 if S==a+1 else a+1
                    if So in s.g and a in s.g[So]: jo=s.g[So][a]; out[S][np.ix_(ia,ic)]+=np.sqrt(1-1/d**2)*M[So][np.ix_(jo,jo)]
        return out
    def coup(s,M):
        out={S:np.zeros_like(M[S]) for S in s.Ss}
        if s.Pi is None:   # large blocks: only one dense matrix, sites 1 and last-1 through one more transposition
            m=s.N; cj=lambda i,X:{S:left(m,S,i,left(m,S,i,X[S]).T).T for S in s.Ss}
            Y=s.cen(M)
            for S in s.Ss: out[S]+=Y[S]
            Y=cj(m-2,s.cen(cj(m-2,M)))
            for S in s.Ss: out[S]+=Y[S]-4*M[S]
            for k in (0,1):
                X=M if k==0 else cj(0,M); Y=s.cen({S:s.C0[S]@X[S]@s.C0[S].T for S in s.Ss}); Y={S:s.C0[S].T@Y[S]@s.C0[S] for S in s.Ss}; Y=Y if k==0 else cj(0,Y)
                for S in s.Ss: out[S]+=Y[S]
            return {S:s.Jl/2*v for S,v in out.items()}
        for P in s.Pi:
            Y=s.cen({S:P[S]@M[S]@P[S].T for S in s.Ss})
            for S in s.Ss: out[S]+=P[S].T@Y[S]@P[S]-M[S]
        return {S:s.Jl/2*v for S,v in out.items()}
    def app(s,A,M):
        C=s.coup(M); return {S:A[S]@M[S]+M[S]@A[S].T+C[S] for S in s.Ss}
    def vec(s,M): return np.concatenate([M[S].ravel() for S in s.Ss])
    def mat(s,v):
        o=0;M={}
        for S in s.Ss: f=s.f[S]; M[S]=v[o:o+f*f].reshape(f,f); o+=f*f
        return M
    def low(s,A,it=80,v=None,tol=1e-8):
        """lowest eigenvalue by Lanczos from a positive start (sector even under everything)"""
        if v is None:
            M={S:np.linalg.eigh(A[S]) for S in s.Ss}; m0=min(w[0] for w,_ in M.values()); v=s.vec({S:np.sqrt(S+1)*(V*np.exp(-1.5*(w-m0)))@V.T for S,(w,V) in M.items()})
        v=v/np.linalg.norm(v); V=[v];al=[];be=[]; eo=9
        for i in range(it):
            w=s.vec(s.app(A,s.mat(V[-1]))); a=w@V[-1]; al.append(a); w-=a*V[-1]
            if len(V)>1: w-=be[-1]*V[-2]
            T=np.diag(al)+np.diag(be,1)+np.diag(be,-1); e,U=np.linalg.eigh(T); b=np.linalg.norm(w)
            if abs(e[0]-eo)<tol or b<1e-10: break
            eo=e[0]; be.append(b); V=(V+[w/b]) if s.dim<60000 or True else V
            if len(V)>(45 if s.dim<3e5 else 9): 
                x=sum(c*q for c,q in zip(U[:,0],V)); return s.low(A,it-i,x,tol) if it-i>0 else (e[0],x)
        x=sum(c*q for c,q in zip(U[:,0],V)); return e[0],x
def reflK(n,K):  # average of K over the leg exchange and the mirror image of the block
    m=2*n; out={}
    def perm(S,g):
        C=np.eye(len(paths(m,S))); cur=list(g)
        for a in range(m):
            for b in range(m-1-a):
                if cur[b]>cur[b+1]: cur[b],cur[b+1]=cur[b+1],cur[b]; C=left(m,S,b,C)
        return C
    for S,k in K.items():
        q=perm(S,[x^1 for x in range(m)]); r=perm(S,[2*(n-1-x//2)+x%2 for x in range(m)]); k=(k+q@k@q.T)/2; out[S]=(k+r@k@r.T)/2
    return out
def NDr(n,w,B,P):  # N,D with shifts 0,1 only
    N,D=ND2(n,w,B,*P); return reflK(n,N),reflK(n,D)
def ND2(k,w,B,tl,tp,Jl,Jp):
    N={S:np.zeros((len(paths(2*k,S)),)*2) for S in spins(2*k)}; D={S:v.copy() for S,v in N.items()}
    for r in (0,1):
        a=1 if r==0 else 0; B0=lift(w,B,k,a); Br=lift(w,B,k,a+r) if r else B0
        for S in B0:
            H0=Hwin0(k,S,Jl,Jp); h2=happ2(k,S,Br[S],tl,tp,Jl,Jp); f=len(H0); nn=np.zeros((f,f)); d=np.zeros((f,f))
            for p,M in B0[S].items():
                if p in h2: nn+=M.T@h2[p]
                if p in Br[S]: d+=M.T@Br[S][p]
            nn-=d@H0; fac=2 if r else 1; N[S]+=fac*(nn+nn.T)/2; D[S]+=fac*(d+d.T)/2
    return N,D
if __name__=="__main__":
    P,B,e=pickle.load(open(sys.argv[1],"rb")); w=int(sys.argv[2]); n=w+2; ehat=float(sys.argv[3]); lams=list(map(float,sys.argv[4].split(","))); t=time.time()
    B={k:v for k,v in B.items()}; N,D=NDr(n,w,B,P); R=Ring(n,P[2]); H={S:Hwin0(n,S,P[2],P[3]) for S in R.Ss}; e0,x0=R.low(H); print("ring 2n =",2*n,"E/(2n)",e0/(2*n),"eps_n",n*ehat-e0/2,"norm K",max(np.abs(np.linalg.eigvalsh(N[S])).max() for S in N),"%.0fs"%(time.time()-t),flush=True)
    M=R.mat(x0); nn=sum((M[S]*(N[S]@M[S])).sum() for S in R.Ss); dd=sum((M[S]*(D[S]@M[S])).sum() for S in R.Ss); print("ring value N/D",nn/dd,"D",dd,flush=True)
    for l in lams:
        c=e+.02
        for _ in range(4):
            mu,x=R.low({S:H[S]-l*(N[S]-c*D[S]) for S in R.Ss},v=x0); g=(n*ehat-mu/2)/l; c+=g/dd
            if abs(g)<2e-5: break
        print("RESULT",sys.argv[1],"lam",l,"c2 %.5f"%c,"(trial %.5f) last g %.1e"%(e,g),"%.0fs"%(time.time()-t),flush=True)
