import numpy as np
c,d,S=.6,1.07,301.
k=np.linspace(.01,3,3000); q=k*k
def g(phi,a=16.):
    u=(a-5*phi)/(5*c); 
    if u<=0: return None
    v=a*(1+u*u)/(5*u); w=1/(1+u*u); A=v*w*(1-2*u*u*w); B=u*w; m11=-c-4*A-q; m12=-4*B; m21=S*(c-A); m22=-S*B-S*d*q; T=m11+m22; Dd=m11*m22-m12*m21; r=np.sqrt((T*T/4-Dd).astype(complex)); lam=(T/2+r).real; i=lam.argmax(); un=k[lam>0]; return u,v,lam[i],k[i],(un.min(),un.max()) if len(un) else None,lam[abs(k-1).argmin()],lam[0]
for p in (2.5,2.35,2.3,2.25,2,1.5,1,.8,.5,.25,.1,0,-.05,-.1,-.2,-.3,-.5): print('phi %.2f'%p,'u0 %.3f v0 %.3f max growth %.4f at k %.3f band %s; growth at k=1 %.4f'%g(p)[:6])
from scipy.optimize import brentq
print('edges phi',brentq(lambda p:g(p)[2],2.1,2.6),[g(brentq(lambda p:g(p)[2],2.1,2.6))[3]],brentq(lambda p:g(p)[2],-.6,.3),g(brentq(lambda p:g(p)[2],-.6,.3))[3]); print('k=1 neutral at phi',brentq(lambda p:g(p)[5],-.6,1.))
