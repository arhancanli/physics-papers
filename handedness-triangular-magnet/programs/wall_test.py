# least energy of a straight wall between the two hands, planar moments at T = 0 (floating point; used only for the estimate "S about 10" in Section 1.4)
# usage: python3 wall_test.py        numpy, scipy; last line must be RESULT ok
# strip of the triangular lattice: period P along e1, M rows, free at the bottom and at the top; hand + at the bottom, hand - at the top
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(20)
def sums(u): return u[:,:-1]+np.roll(u,-1,0)[:,:-1]+u[:,1:], np.roll(u,-1,0)[:,:-1]+np.roll(u,-1,0)[:,1:]+u[:,1:]     # t-, t+ : sum of the three moments
def fun(p,P,M):
    u=np.exp(1j*p.reshape(P,M)); a,b=sums(u); f=np.zeros_like(u)                    # f_x: sum over the triangles at x of their moment sums
    f[:,:-1]+=a; f[:,1:]+=a; f[:,1:]+=b; g=np.zeros_like(u); g[:,:-1]+=a+b; g[:,1:]+=b; f+=np.roll(g,1,0)
    return .25*((abs(a)**2).sum()+(abs(b)**2).sum()), (-.5*(f.conj()*u).imag).ravel()
M=24; best={}
p=rng.uniform(0,6,18); e0,g0=fun(p,3,6); h=1e-6                                       # check of the gradient
num=np.array([(fun(p+h*np.eye(18)[i],3,6)[0]-fun(p-h*np.eye(18)[i],3,6)[0])/(2*h) for i in range(18)]); ok=abs(num-g0).max()<1e-7
for P in(3,6,12):
    x,y=np.meshgrid(np.arange(P),np.arange(M),indexing="ij"); c=(x-y)%3; best[P]=(9.,0)
    for k in range(60):
        s=np.where(y<M//2+rng.integers(0,2,(P,1))*rng.integers(0,2),1,-1); q=s*2*np.pi/3*c+np.where(s<0,rng.uniform(0,2*np.pi),0)+.2*rng.normal(size=c.shape)*(abs(y-M/2)<3)
        r=minimize(fun,q.ravel(),args=(P,M),jac=True,method="L-BFGS-B",options={"maxiter":4000}); u=np.exp(1j*r.x.reshape(P,M)); t=(u.conj()*np.roll(u,-1,0)).imag
        if (t[:,0]>0).all() and (t[:,-1]<0).all() and r.fun/P<best[P][0]: a,b=sums(u); best[P]=(r.fun/P,((abs(a)**2>=1-1e-9).sum()+(abs(b)**2>=1-1e-9).sum())/P)
    print("period %2d: energy of the wall per lattice spacing %.4f J, bad triangles per spacing %.3f"%(P,*best[P]))
w=best[12][0]; print("three rows of product state cost 3 * 3/2 J S per spacing: less than the wall only for S > %.1f (turning the neighbours not counted)"%(4.5/w))
print("RESULT ok" if ok and .70<w<.75 else "RESULT FAIL")
