# Theorem 3: constant heat rate, one wall temperature around the section: Nu <= f Re/2, i.e. q = (int U)^3/(A^2 G int U psi) <= 1, -Lap psi = U.
import numpy as np
def q(a,K,U=None):
    U=np.linalg.solve(K,a) if U is None else U; psi=np.linalg.solve(K,a*U); return (a@U)**3/(a.sum()**2*(a*U)@psi),(a@U)/a.sum()/U.max()
def radial(e,d):
    c=(e[1:]+e[:-1])/2; n=len(c); vol=abs(e[1:]**(d+1)-e[:-1]**(d+1))/(d+1); lg=(lambda x,y:1/abs(np.log(y/x))) if d else (lambda x,y:1/abs(y-x))
    K=np.zeros((n,n)); K[0,0]=lg(e[0],c[0])
    for i in range(n-1): g=lg(c[i],c[i+1]); K[i,i]+=g;K[i+1,i+1]+=g;K[i,i+1]-=g;K[i+1,i]-=g
    return vol,K
r=q(*radial(np.linspace(0,1,801),0))[0]; print("slots 2Nu/(f Re) %.4f  exact 2*8.2353/24 = %.4f"%(r,2*140/17/24))
r=q(*radial(1-np.linspace(0,1,801)*(1-1e-9),1))[0]; print("round pipe       %.4f  exact 2*(48/11)/16 = %.4f"%(r,6/11))
for R in (2,3,5,10,100,1e4,1e8,1e16):
    r,m=q(*radial(np.exp(np.linspace(0,np.log(R),601)),1)); print("ring cell R/r0 %.3g: %.4f  lower bound (mean/max)^2 %.4f"%(R,r,m*m))
rng=np.random.default_rng(3); b=0
for t in range(20000):
    n=rng.integers(2,7); a=np.exp(rng.normal(0,2,n)); G=np.exp(rng.normal(0,3,(n,n))); G=np.triu(G,1); G+=G.T; K=np.diag(G.sum(1)+np.exp(rng.normal(0,2,n)))-G; b=max(b,q(a,K)[0])
print("20000 random networks: largest %.6f, at most 1: %s"%(b,b<=1+1e-9))
a,K=radial(np.linspace(0,1,801),0); c=q(a,K,np.ones(len(a)))[0]      # one speed everywhere between plates, friction law broken
print("CONTROL one speed up to the wall: %.4f must exceed 1: %s"%(c,"ok" if c>1 else "CONTROL FAILED"))
