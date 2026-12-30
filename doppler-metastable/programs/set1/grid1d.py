# 1D momentum jump process on a grid of spacing 1/K, isotropic recoil (kappa uniform on [-1,1], trapezoid weights). Stationary law by a sparse solve.
# prints kT/(hbar Gamma/2) for delta=-Gamma/2 (exact 1D small-eps value 2/3) and the tail exponent against 2-3a (tau=1/3: 4a/(1+tau)=3a)
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys
def stat(a,b,K,P):
    n=int(P*K);p=np.arange(-n,n+1)/K;N=len(p);w=np.ones(2*K+1);w[0]=w[-1]=.5;w/=w.sum()
    rp=1/((p+a)**2+b*b);rm=1/((p-a)**2+b*b)
    rows=[];cols=[];vals=[]
    idx=np.arange(N)
    for l in range(-K,K+1):
        for r,s in((rp,K),(rm,-K)):
            t=np.clip(idx+s-l,0,N-1); rows.append(t);cols.append(idx);vals.append(r*w[l+K])
    A=sp.csc_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),shape=(N,N))-sp.diags(rp+rm)
    A=A.tolil();c=N//2
    A=A.tocsc(); B=A[:, :].tolil()
    keep=np.r_[0:c,c+1:N]; rhs=-A[keep][:,[c]].toarray().ravel(); W=np.empty(N);W[c]=1;W[keep]=sl.spsolve(A[keep][:,keep].tocsc(),rhs)
    return p,W/W.sum(),1/3+1/(6*K*K)
for eps,P in((.1,60),(.03,90),(.01,120)):
    b=1/(2*eps);a=b+.5;p,W,tau=stat(a,b,8,P);x2=(W*p*p).sum()
    print(f"eps={eps} b={b:.3f} <p^2>={x2:.4f} kT/(Gamma/2)={x2/b:.4f}  small-eps value (1+tau)/2={(1+tau)/2:.4f}")
for a,b in((1.3,.5),(1.6,1.),(2.5,1.)):
    p,W,tau=stat(a,b,6,400);f=lambda x:np.log(W[np.argmin(abs(p-x))])
    print(f"a={a} b={b} tail exponent between 60 and 120: {(f(120)-f(60))/np.log(2):.3f}  predicted 2-4a/(1+tau)={2-4*a/(1+tau):.3f}")
print("RESULT done")
