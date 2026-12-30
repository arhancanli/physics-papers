"""direct optimisation of the certificate value for w = 5 (see pairdir.py), low memory. args: start.pkl w ehat c-list lam0 maxit out.pkl"""
from big import *; from scipy.optimize import minimize
class BD(Big):
    def __init__(s,w,P,ehat,delta=3e-3):
        super().__init__(w,P,cut=1e-9); s.ehat=ehat; s.inv={}
        for S in s.Ss: e,V=np.linalg.eigh(s.rw[S]); q=np.sqrt(np.maximum(e,0)+delta); s.VV[S]=V/q; s.inv[S]=V*q
        s.shapes=[(p,S,len(paths(2*w-2,S)),s.VV[S].shape[1]) for p in s.al for S in s.Ss]; s.x=s.x0
    def zof(s,B): return np.concatenate([(B.get((p,S),np.zeros((len(paths(2*s.w-2,S)),len(paths(2*s.w,S)))))@s.inv[S]).ravel() for p,S,_,_ in s.shapes])
    def f(s,z,c):
        B=symmetrize(s.w,s.toB(z)); N,D=s.KD(B); A={S:s.H[S]-N[S]+c*D[S] for S in s.R.Ss}; del N,D; e,x,r=low2(s.R,A,x=s.x,m=6,tol=3e-6,it=60); s.x=x; M=s.R.mat(x); s.rho={S:(M[S]@M[S].T+M[S].T@M[S])/2 for S in s.R.Ss}; k,g=s.app(s.zof(B)); s.cnt+=1; v=s.k*s.ehat-e/2; s.last=v
        if s.cnt%10==0: print("      eval",s.cnt,"Gamma %.3e res %.0e"%(v,r),flush=True)
        return v,2*(k-c*g)
    def opt(s,z,c,it):
        t=time.time(); best=[9,z]; s.cnt=0
        def f(z):
            v,g=s.f(z,c)
            if v<best[0]: best[0]=v;best[1]=z.copy()
            return v*1e3,g*1e3
        minimize(f,z,jac=True,method="L-BFGS-B",options=dict(maxiter=it,maxcor=10,maxfun=int(1.3*it)+2)); print("   c",c,"Gamma %.3e"%best[0],"evals",s.cnt,"%.0fs rss %.0f MB"%(time.time()-t,rss()),flush=True); return best
if __name__=="__main__":
    a=sys.argv; P,B,e=pickle.load(open(a[1],"rb")); w=int(a[2]); s=BD(w,P,float(a[3])); z=s.zof(B)*np.sqrt(float(a[5]))
    for c in map(float,a[4].split(",")):
        b=s.opt(z,c,int(a[6]))
        if b[0]<0: z=b[1]; pickle.dump((P,symmetrize(w,s.toB(z)),c),open(a[7],"wb")); print("RESULT",P,"c2",c,"Gamma",b[0],flush=True)
        else: break
