# Tables of the law, and the best simple ladders (jump rates d_k: k->k-1 into the beam, u_k: k-1->k pump). FLOATING POINT. Written from the statements.
import numpy as np, resource, scipy.optimize as so
from scipy.special import jv
from scipy.optimize import brentq
rng=np.random.default_rng(5); ok=True
c=lambda n:np.cos(np.pi/(n+2)); lim=lambda x:2*x/(1-x)**2
def j1(v):
    a=max(v,0)+1e-6; x=np.linspace(a,a+2.6*max(v+1,0)**(1/3)+5,5000); y=jv(v,x); i=np.nonzero((y[1:-1]*y[2:]<0)&np.isfinite(y[1:-1]))[0][0]+1; return brentq(lambda t:jv(v,t),x[i],x[i+1],xtol=1e-13)
V=np.r_[-1+np.geomspace(1e-3,1,60),np.geomspace(.02,3e5,620)]; J=np.array([j1(v) for v in V])
def f(mu):
    i=np.argmin((V+1+mu)/J); r=so.minimize_scalar(lambda v:(v+1+mu)/j1(v),bounds=(V[max(i-1,0)],V[min(i+1,len(V)-1)]),method="bounded",options=dict(xatol=1e-10)); return min(r.fun,(V[i]+1+mu)/J[i])
def feig(mu,K=600):                       # the same number from a matrix: max of s'Js at mean k = mu (lower bound by duality: min over lam of top(J-lam k)+lam mu)
    k=np.arange(K); g=lambda la:np.linalg.eigvalsh(np.diag(-la*k[:K])+np.diag(np.ones(K-1)/2,1)+np.diag(np.ones(K-1)/2,-1))[-1]+la*mu
    return so.minimize_scalar(g,bounds=(1e-4,20),method="bounded",options=dict(xatol=1e-7)).fun
print("1. law for a store of at most n quanta\n  n   c=cos(pi/(n+2))  2^c     n/(n+2)   C limit 2c/(1-c)^2   (cot^4-1)/2   .0821(n+2)^4")
for n in list(range(1,11))+[20,50]:
    q=(1/np.tan(np.pi/(2*(n+2)))**4-1)/2; ok&=abs(q/lim(c(n))-1)<1e-9
    print("%3d   %.6f       %.4f   %.4f   %12.2f   %12.2f   %12.2f"%(n,c(n),2**c(n),n/(n+2),lim(c(n)),q,8/np.pi**4*(n+2)**4))
print("2. mean law f(M), by Bessel zeros and by matrices (600 levels)")
for m in (.1,.32,.5,1,2,3,5,10,20): a=f(m); b=feig(m) if m<=10 else a; ok&=abs(a-b)<2e-4; print("   M=%5.2f f=%.5f matrix %.5f  C limit %.2f"%(m,a,b,lim(a)))
g=[(1-f(m))*m*m for m in (10,20,40)]; ok&=g[0]<g[1]<g[2]<.9468 and g[2]>.89   # must rise towards the limit .9468; best order about (.81 M)^3, so the grid must reach it
a=f(40); print("   (1-f)M^2 at 40: %.4f, C/M^4 %.4f (limits .9468, 2.2312)"%((1-a)*1600,lim(a)/40**4))
def ladder(x):
    n=(len(x)+1)//2; d=np.exp(x[:n]); u=np.exp(np.r_[0,x[n:]])
    p=np.r_[1,np.cumprod(u/d)]; p/=p.sum(); D=np.r_[0,d]; U=np.r_[u,0]
    A=np.diag(-.5*(D[:-1]+D[1:]+U[:-1]+U[1:]))+np.diag(np.sqrt(d[:-1]*d[1:]),1)+np.diag(np.sqrt(u[:-1]*u[1:]),-1)
    l=np.sqrt(d); a=l*p[1:]; return A,l,a,p
def C(x): A,l,a,p=ladder(x); return -2*l@np.linalg.solve(A,a)
def res(x,y): A,l,a,p=ladder(x); I=np.eye(len(l)); v=np.linalg.solve(y*I-A,a); N=2*l@v; return N, 2*y*(l@np.linalg.solve(y*I-A,v))
print("3. best simple ladders (any rates): photons in the best long mode, against the limit for a Lorentzian line; largest ratio of law 3 over all filters")
for n in (1,2,3,4,6,8,12):
    b=max((so.minimize(lambda x:-np.log(C(x)),rng.normal(size=2*n-1)*.3+np.r_[np.log(1+np.arange(n)*0.),np.zeros(n-1)],method="L-BFGS-B",options=dict(maxiter=400)) for s in range(3)),key=lambda r:-r.fun)
    x=b.x; A,l,a,p=ladder(x); F=l@a; w=np.linalg.eigvals(A).real.max(); ys=-w*np.logspace(-3,4,200); r=max((lambda t:t[1]/(t[0]+.5))(res(x,y)) for y in ys)/c(n); ok&=r<1 and C(x)<lim(c(n))
    print("   n=%2d C=%9.3f  limit %9.1f  C/limit %.3f  4 x flux/line width %.3f  mean store %.2f  law 3 ratio %.3f"%(n,C(x),lim(c(n)),C(x)/lim(c(n)),4*F/(-2*w),p@np.arange(n+1),r))
print("ALL OK" if ok else "FAIL"); print("peak MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
