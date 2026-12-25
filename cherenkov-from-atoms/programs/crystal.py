# lattice sums of the cubic crystal of polarisable balls (a=1,c=1, Gaussian units). Floating point.
import numpy as np
from math import gamma,pi
from scipy.special import jv,beta
TP=2*pi
def ghball(x):                       # uniform ball, x=Q r0
    x=np.asarray(x,float); y=np.ones_like(x); s=x>1e-2
    z=x[s]; y[s]=3*(np.sin(z)-z*np.cos(z))/z**3; y[~s]=1-x[~s]**2/10+x[~s]**4/280
    return y
MM=3                                 # auxiliary form factor (1-4r^2)^3 of radius 1/2 for the static sums
def ghaux(Q):
    x=np.maximum(np.asarray(Q,float)/2,1e-6); nu=MM+1.5
    return np.where(x<1e-3,1-x*x/(2*(2*nu+2)),gamma(nu+1)*(2/x)**nu*jv(nu,x))
G2AUX=(pi/4)*beta(1.5,2*MM+1)/((pi/4)*beta(1.5,MM+1))**2
def lat(n):
    r=np.arange(-n,n+1); g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1).T
    return TP*g[(g**2).sum(1)<=n*n]
GS=lat(8)
class Crystal:
    def __init__(s,r0,nd=None): s.r0=r0; s.GD=lat(nd or 14); s.GP=None
    def static(s,K):                 # M(K,0), valid for every r0<=1/2
        Q=K+GS; q2=(Q**2).sum(1); w=ghaux(np.sqrt(q2))**2/np.maximum(q2,1e-300)
        return (4*pi/3)*G2AUX*np.eye(3)-4*pi*np.einsum('i,ij,ik->jk',w,Q,Q)
    def M(s,K,w):                    # full lattice sum with G=0 term, static self field removed
        Q=K+s.GD; q2=(Q**2).sum(1); c=ghball(np.sqrt(q2)*s.r0)**2/(q2-w*w)
        return s.static(K)+4*pi*w*w*(c.sum()*np.eye(3)-np.einsum('i,ij,ik->jk',c/q2,Q,Q))
    def f(s,Kp,w,v,b,n=40):          # field of the charge (q=1) on the atom at 0, path b+vt e_z ; all lateral G
        if s.GP is None:
            r=np.arange(-n,n+1); s.GP=TP*np.array(np.meshgrid(r,r,indexing='ij')).reshape(2,-1).T
        k=np.column_stack([Kp+s.GP,np.full(len(s.GP),w/v)]); k2=(k**2).sum(1)
        e=-k/v; e[:,2]+=w
        c=4j*pi*ghball(np.sqrt(k2)*s.r0)/(k2-w*w)*np.exp(-1j*(s.GP@b))
        return (c[:,None]*e).sum(0)
