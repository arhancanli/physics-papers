"""Border functions (floating point, no part of a proof): right null functions phi_i and left null functions g_i of P(lam) at the three eigenvalues 0 (n=0), i om and the meander mode (n=1), restricted to r<1, as Zernike coefficients (12 per mode).
usage: border.py SP1.npz OUT.npz M"""
import sys, os; av=sys.argv[:]; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); sys.argv=[av[0],av[1],"20","15","0","0","4"]
import disk as d, numpy as np
from disk import *
from fem2 import zern
def adj(o,g):
    n=d.n; g=g.reshape(nb,3*n); y=g.copy()
    for I in range(nb-1): y[I+1]=y[I+1]-o.W[I].conj().T@y[I]
    x=np.zeros_like(y)
    for I in range(nb-1,-1,-1):
        t=y[I]
        if I<nb-1: t=t-np.einsum("ijm,im->jm",o.lo[I+1].conj(),x[I+1].reshape(3,n)).ravel()
        x[I]=lu_solve(o.f[I],t,trans=2,check_finite=False)
    return x.reshape(nr,n)
MB=int(av[3]); out={}; rg=np.random.default_rng(1); ri=d.r[d.r<1]; phi=k*(np.sqrt(ri**2+r0**2)-r0)+be*.5*np.log(1+ri**2/r0**2)
def fit(U,mm):                                            # U: values on the circles r_i in the sheared angle -> coefficients
    U=U[:len(ri)]*np.exp(1j*np.outer(phi,mm)); o=np.zeros((len(mm),12),complex)
    for i,m_ in enumerate(mm):
        if abs(m_)<=24: B=zern(m_,4,ri**2)[0]*np.sqrt(ri); o[i,:4]=np.linalg.lstsq(B.T,U[:,i]*np.sqrt(ri),rcond=None)[0]
    return o
for name,c,lam in (("a0",0,2e-4),("a1",1,1j*om+2e-4),("a2",1,-.1574+1.3016j)):
    d.m=np.arange(c-M,c+M+1); o=Op(lam); n=d.n; u=rg.normal(size=(nr,n))+0j; u=o.solve(u); u/=np.linalg.norm(u); u=o.solve(u); s=np.linalg.norm(u); u/=s; v=rg.normal(size=(nr,n))+0j; v=adj(o,v); v/=np.linalg.norm(v); v=adj(o,v); v/=np.linalg.norm(v); v=v/d.r[:,None]
    P=[]; 
    for w in (u,v):
        F=fit(w,d.m); F/=np.linalg.norm(F); G_=np.zeros((2*MB+1,12),complex); G_[MB-M:MB+M+1]=F; P.append(G_); rho=np.sqrt((np.abs(w)**2).sum(1)*d.r*h); print(name,"growth of the inverse %.1e"%s,"profile |w| at r=.5,1,2,3,5,10:",np.round([rho[int(x/h)]/rho[:20].max() for x in (.45,1,2,3,5,10)],3))
    out["phi_"+name],out["g_"+name]=P
np.savez(av[2],**out); print("RESULT borders",{k_:v.shape for k_,v in out.items()})
