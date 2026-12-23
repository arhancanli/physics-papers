# Floating-point evaluation of the lattice sums (Ewald splitting 0.8) and of the final inequality (graded midpoint rule, exact lam_q(k), no cells, no majorant).
import os,sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from math import pi,log,sqrt
from scipy.special import erfc
BONDS={'bcc':[(1,0,0),(0,1,0),(0,0,1),(1,1,1)],'fcc':[(1,0,0),(0,1,0),(0,0,1),(1,-1,0),(0,1,-1),(1,0,-1)]}
H=lambda x:-x*log(x)-(1-x)*log(1-x)
def that(sk,u1,u2,a=.8):                                               # sum over x of |x|^-3 cos(k.x), k=2 pi u, nearest distance 1
    ar=sqrt(1-sk*sk/4.); S=-2/3*a**1.5*np.ones_like(u1)
    for i in range(-6,7):
        for j in range(-6,7):
            q=(i*i+sk*i*j+j*j)/ar
            if 0<q<14/a: y=pi*a*q; S=S+(sqrt(y)*np.exp(-y)+sqrt(pi)/2*erfc(sqrt(y)))/(pi*q)**1.5*np.cos(2*pi*(u1*i+u2*j))
            x,y=i+u1,j+u2; Q=(x*x-sk*x*y+y*y)/ar; S=S+2*sqrt(a)*np.exp(-pi*Q/a)-2*pi*np.sqrt(Q)*erfc(np.sqrt(pi*Q/a))
    return 2*pi*S*ar**-1.5
class Raw2:
    P=2.
    def __init__(s,sk,n=22):
        t=(np.arange(2*n)+.5)/n-1; x=.5*np.sign(t)*abs(t)**3; w=1.5*t*t/n; U,V=np.meshgrid(x[n:],x,indexing='ij'); s.w=2*np.outer(w[n:],w).ravel(); s.u=(U.ravel(),V.ravel())
        s.z=float(that(sk,np.zeros(1),np.zeros(1))[0]); T=lambda a,b:that(sk,a,b); t0=T(*s.u); s.om=1-t0/s.z; m=len(t0); s.lam=np.empty((m,m))
        for i in range(m): s.lam[i]=(t0-.5*(T(s.u[0]+s.u[0][i],s.u[1]+s.u[1][i])+T(s.u[0]-s.u[0][i],s.u[1]-s.u[1][i])))/s.z
        s.dip=True
class Raw3:
    P=1.5
    def __init__(s,nm,n=18):
        v=np.array(BONDS[nm]); t=(np.arange(2*n)+.5)/n-1; x=pi*np.sign(t)*t*t; w=2*pi*abs(t)/n; X=np.meshgrid(x[n:],x,x,indexing='ij'); W=np.meshgrid(w[n:],w,w,indexing='ij'); c=np.cos(v@np.stack([a.ravel() for a in X]))
        s.w=2*np.prod([a.ravel() for a in W],0)/(2*pi)**3; s.om=1-c.mean(0); s.ca=abs(c).mean(0); s.z=2.*len(v); s.dip=False
ETA=np.concatenate([np.geomspace(.004,.2,20),np.linspace(.22,1.3,30)])
def raw(S,r,y,T,s,steps=3):
    Tz=T/S.z; ta=Tz*H(r); w=y+ta/r**2; E=r-r*r*(1-y); zb=1-2*r; n0=s*r*(1-r); C=min(2*E+zb*r*(v+w/v) for v in (.05,.08,.12,.18,.25,.35,.5,.7,1.)) if S.dip else np.min([2*E+4*E*E*S.ca+zb*r*(v+w/v) for v in (.05,.08,.12,.18,.25,.35,.5,.7,1.)],0)
    C=C+(4*r*E if S.dip else 0); g0=(r if S.dip else E)/n0; g=np.full(len(S.om),g0); best=-9
    for k in range(steps+1 if S.dip else 1):
        aw=(.5*np.maximum(np.sqrt(g*(C/S.om+zb*zb))-zb,0)+Tz*g/S.om)*S.w; best=max(best,max((e*(r-n0)-r*r*(1-y)-np.maximum(e-S.om,0)@aw)/(e*r) for e in ETA))
        if S.dip and k<steps:
            X=np.min([f*S.om*(r-n0)+np.maximum(S.lam-(f*S.om)[:,None],0)@aw for f in (0,.05,.1,.15,.2,.28,.38,.5,.7,1.)],0); g=np.minimum(g0,1+X/(n0*S.om))
    return best
