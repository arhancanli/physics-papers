#!/usr/bin/env python3
# floating point: approximate stripe solution (phi=0), wave number k^2=p/q, file for exist.py.  usage: genstripe.py n Kw p q OUT.npz
import sys, numpy as np
a,c,d=16.,.6,1.07; n,Kw,p,q=[int(x) for x in sys.argv[1:5]]; k=(p/q)**.5
N=8*n; x=2*np.pi*np.arange(N)/N; j=np.arange(n+1); C=np.cos(np.outer(j,x))*np.where(j==0,1,2)[:,None]; P=np.cos(np.outer(j,x))/N; I=np.eye(n+1)
def newton(z,k):
    Q=(k*j)**2
    for t in range(60):
        u=z[:n+1]@C; v=z[n+1:]@C; w=1/(1+u*u); fh=P@(u*v*w); R=np.r_[-Q*z[:n+1]-c*z[:n+1]-4*fh,-d*Q*z[n+1:]+c*z[:n+1]-fh]; R[0]+=a
        MA=(P*(v*(1-u*u)*w*w))@C.T; MB=(P*(u*w))@C.T; dz=np.linalg.solve(np.block([[np.diag(-Q-c)-4*MA,-4*MB],[c*I-MA,np.diag(-d*Q)-MB]]),-R); z=z+dz
        if not np.isfinite(dz).all() or abs(z).max()>1e4: return None
        if abs(dz).max()<1e-13: break
    return z if abs(z[1])>1e-2 else None
u0=a/5/c
for amp in (.6,1.,.3,1.5,-1,-1.5,.8,1.2,2.,-.6,-2):
    z=np.zeros(2*n+2); z[0]=u0; z[n+1]=a*(1+u0*u0)/(5*u0); z[1]=z[n+2]=amp; z=newton(z,1.1)
    if z is not None and (z[:n+1]@C).min()>0 and abs(z[1])>1.8: break
else: sys.exit('no start')
for kk in np.linspace(1.1,k,6)[1:]: z=newton(z,kk)
u=z[:n+1]@C; v=z[n+1:]@C; W=P@(1/(1+u*u)); 
nw=np.arange(Kw+1); Wc=np.array([(np.cos(m*x)/(1+u*u)).mean() for m in nw])
print('stripe k %.4f u1 %.6f u %.4f..%.4f v %.3f..%.3f tails %.1e %.1e'%(k,z[1],u.min(),u.max(),v.min(),v.max(),abs(z[n-3:n+1]).max(),abs(Wc[-3:]).max()))
np.savez(sys.argv[5],m=np.c_[j,0*j],u=z[:n+1],v=z[n+1:],mw=np.c_[nw,0*nw],w=Wc,k2=np.array([p,q]),Rt=np.array(100),lat=1)
