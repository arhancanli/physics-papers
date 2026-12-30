"""lower bound of the ring energy by the positive cone: if W_S > 0 and Hop(W)_S >= mu W_S for all S then every energy of the ring is >= mu."""
import numpy as np, sys, pickle, time
from ring import *
def flip(R,M): return {S:(-1)**(S//2)*M[S] for S in R.Ss}
def mu_of(R,A,W):  # W in the sign convention of the cone
    Y=flip(R,R.app(A,flip(R,W))); out=9e9; ok=True
    for S in R.Ss:
        w,V=np.linalg.eigh((W[S]+W[S].T)/2)
        if w[0]<=0: return -9e9
        T=V/np.sqrt(w); out=min(out,np.linalg.eigvalsh(T.T@((Y[S]+Y[S].T)/2)@T)[0])
    return out
def refine(R,A,x,rounds=8,tol=3e-13):
    """repeated Lanczos with full reorthogonalisation"""
    for r in range(rounds):
        V=[x/np.linalg.norm(x)];al=[];be=[]
        for i in range(40):
            w=R.vec(R.app(A,R.mat(V[-1]))); a=w@V[-1]; al.append(a)
            for _ in range(2):
                for q in V: w=w-q*(q@w)
            b=np.linalg.norm(w)
            if b<1e-13: break
            be.append(b); V.append(w/b)
        m=len(al); T=np.diag(al)+np.diag(be[:m-1],1)+np.diag(be[:m-1],-1); e,U=np.linalg.eigh(T); x=sum(c*q for c,q in zip(U[:,0],V)); x/=np.linalg.norm(x)
        y=R.vec(R.app(A,R.mat(x))); e0=y@x; res=np.linalg.norm(y-e0*x)
        if res<tol: break
    return e0,x,res
def cone(R,A,x,etas=(1e-14,1e-13,1e-12,1e-11,1e-10,1e-9,1e-8,1e-7)):
    M=flip(R,R.mat(x)); s=np.sign(np.trace(M[R.Ss[0]])); best=(-9e9,None,None)
    M={S:s*(M[S]+M[S].T)/2/np.sqrt(S+1.0)*np.sqrt(S+1.0) for S in R.Ss}
    # full matrix = sum_S M_S/sqrt(2S+1) x 1 ; identity in the full space corresponds to M_S = sqrt(2S+1)
    for e in etas:
        W={S:M[S]+e*np.sqrt(S+1.0)*np.eye(R.f[S]) for S in R.Ss}
        m=mu_of(R,A,W)
        if m>best[0]: best=(m,e,W)
    return best,min(np.linalg.eigvalsh(M[S])[0] for S in R.Ss)
if __name__=="__main__":
    P,B,e=pickle.load(open(sys.argv[1],"rb")); w=int(sys.argv[2]); n=w+2; ehat=float(sys.argv[3]); lam=float(sys.argv[4]); c2=float(sys.argv[5]); t=time.time()
    N,D=NDr(n,w,B,P); R=Ring(n,P[2]); H={S:Hwin0(n,S,P[2],P[3]) for S in R.Ss}
    e0,x0=R.low(H); e0,x0,rs=refine(R,H,x0); print('residual',rs); (m,et,W),mn=cone(R,H,x0); print("undoped ring: Lanczos",e0,"cone",m,"eta",et,"smallest eigenvalue of W",mn,"%.0fs"%(time.time()-t),flush=True)
    A={S:H[S]-lam*(N[S]-c2*D[S]) for S in R.Ss}; e1,x1=R.low(A,v=x0); e1,x1,rs=refine(R,A,x1); print('residual',rs); (m,et,W),mn=cone(R,A,x1); print("lam",lam,"c2",c2,"Lanczos",e1,"cone",m,"eta",et,"minW",mn,"needed >",2*n*ehat,"RESULT","OK" if m>2*n*ehat else "NO","slack in c2 about",(m-2*n*ehat)/2/lam,"%.0fs"%(time.time()-t),flush=True)
