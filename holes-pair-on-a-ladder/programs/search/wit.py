"""witness for the cone check: W = g (G - mu)^(-1) 1 with mu = E - g; then G(W) - mu W = g 1 up to rounding, and W > 0."""
from big import *
def witness(R,A,g,x=None,log=False,m=6):
    """returns mu, W (cone convention), least eigenvalue of G(W)-mu W in the full space"""
    if R.dim<3e5:
        e,x=R.low(A,v=x); e,x,rs=refine(R,A,x,rounds=100,tol=2e-12)
    else: e,x,rs=low2(R,A,x=x,m=m,tol=1e-12,it=400)
    mu=e-g; one=R.vec({S:(-1)**(S//2)*np.sqrt(S+1.0)*np.eye(R.f[S]) for S in R.Ss}); t=x@one
    if t<0: x=-x; t=-t
    b=one-t*x; w=np.zeros_like(b); r=b.copy(); p=r.copy(); rr=r@r; r0=rr
    for i in range(4000):
        q=R.vec(R.app(A,R.mat(p)))-mu*p; al=rr/(p@q); w+=al*p; r-=al*q; r-=x*(x@r); n=r@r
        if n<1e-18*r0: break
        p=r+(n/rr)*p; rr=n
    W=flip(R,R.mat(t*x+g*w)); W={S:(W[S]+W[S].T)/2 for S in R.Ss}; Y=flip(R,R.app(A,flip(R,W))); z=min(np.linalg.eigvalsh(((Y[S]+Y[S].T)/2-mu*W[S])/np.sqrt(S+1))[0] for S in R.Ss); wm=min(np.linalg.eigvalsh(W[S])[0] for S in R.Ss)
    if log: print("   E",e,"mu",mu,"res %.0e cg %d slack %.2e W>= %.2e"%(rs,i,z,wm),flush=True)
    return mu,W,z
