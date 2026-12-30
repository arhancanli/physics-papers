"""writes the guess W for the cone check (path basis). args: C.pkl w P-override? ehat lam c2 out"""
import sys,pickle; from cone import *
def make(P,B,w,ehat,lam,c2,verbose=True):
    n=w+2; N,D=NDr(n,w,B,P); R=Ring(n,P[2]); H={S:Hwin0(n,S,P[2],P[3]) for S in R.Ss}; A={S:H[S]-lam*(N[S]-c2*D[S]) for S in R.Ss}
    e1,x1=R.low(A); e1,x1,rs=refine(R,A,x1); M=flip(R,R.mat(x1)); s=np.sign(np.trace(M[0])); mu=2*n*ehat; best=(-9,None,None)
    for eta in (1e-12,1e-11,1e-10,1e-9,3e-9,1e-8,3e-8,1e-7,3e-7,1e-6):
        W={S:s*(M[S]+M[S].T)/2+eta*np.sqrt(S+1.0)*np.eye(R.f[S]) for S in R.Ss}; Y=flip(R,R.app(A,flip(R,W))); z=min(np.linalg.eigvalsh(((Y[S]+Y[S].T)/2-mu*W[S])/np.sqrt(S+1))[0] for S in R.Ss)
        if z>best[0]: best=(z,eta,W)
    if verbose: print("ring energy",e1,"mu",mu,"gap",e1-mu,"eta",best[1],"least eigenvalue",best[0],flush=True)
    return best,e1-mu
if __name__=="__main__":
    P,B,e=pickle.load(open(sys.argv[1],"rb")); w=int(sys.argv[2]); ehat,lam,c2=map(float,sys.argv[3:6]); b,g=make(P,B,w,ehat,lam,c2); pickle.dump((P,B,w,ehat,lam,c2,b[2]),open(sys.argv[6],"wb"))
