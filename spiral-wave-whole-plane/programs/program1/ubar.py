# the approximate spiral ubar: cells r<Rs from newton_fe (npz), r>=Rs series ; and its continuation in the same elements
import numpy as np
from fe import *
class Ubar:
    def __init__(s,f):
        z=np.load(f); s.om=float(z['om']);s.k=float(z['k']);s.a=z['a'];s.qh=z['qh'];s.t0=float(z['t0']);s.s=float(z['s']);s.nod=z['nod'];s.cell=z['cell'];s.c0=z['c0'];s.g0=z['g0'];s.p=tuple(z['p'])
        D0,MU,nb,h,Rs,J,JJ=z['par']; s.D0=int(D0);s.MU=int(MU);s.nb=int(nb);s.h=float(h);s.Rs=float(Rs);s.J=int(J);s.JJ=int(JJ); s.m=np.arange(s.MU+1)
    def far(s,r):
        a=s.a; r=np.atleast_1d(np.asarray(r,float)); ph=a[0]*r+a[1]*np.log(r)-sum(a[j]*r**(1-j)/(j-1) for j in range(2,len(a)))+s.t0; ar=sum(a[j]*r**-float(j) for j in range(len(a)))
        g=sum(s.qh[j][None,:]*(r**-float(j))[:,None] for j in range(len(s.qh))); gr=sum(-j*s.qh[j][None,:]*(r**(-j-1.))[:,None] for j in range(len(s.qh))); m=np.arange(g.shape[1]); E=np.exp(1j*np.outer(ph,m))
        o=np.zeros((len(r),s.MU+1),complex); d=o.copy(); n=min(g.shape[1],s.MU+1); o[:,:n]=(g*E)[:,:n]; d[:,:n]=((gr+1j*m*ar[:,None]*g)*E)[:,:n]; return o,d
    def extend(s,J2):   # continue the element data to J2 cells by projection of the series
        if J2<=s.J: return
        R=Rad(s.nb,s.h,30); hh=s.h/2; nod=[s.nod];cell=[s.cell]
        for j in range(s.J+1,J2+1):
            r=1+s.h*j; u,d=s.far(r); q=np.sqrt(r); nod.append(np.array([[q*u[0]/hh**1.5,(q*d[0]+u[0]/2/q)/hh**.5]]))
        s.nod=np.concatenate(nod); B=R.B0[2:-2]
        for j in range(s.J+1,J2+1):
            r=1+s.h*(j-1)+hh*(R.x+1); y=s.far(r)[0]*np.sqrt(r)[:,None]-s.poly(R,j,nodal=True); cell.append(np.linalg.solve((B*R.wq)@B.T,(B*R.wq)@y)[None])
        s.cell=np.concatenate(cell)
    def poly(s,R,j,nodal=False,d=0):  # ztilde modes on the nodes of R (columns m>=0)
        B=(R.B0,R.B1,R.B2)[d]; L=s.nod[j-1];Ri=s.nod[j]; o=np.outer(B[0],L[0])+np.outer(B[1],L[1])+np.outer(B[-2],Ri[0])+np.outer(B[-1],Ri[1]); return o if nodal else o+B[2:-2].T@s.cell[j]
    def disk(s,D): return np.stack([np.concatenate([s.c0[m][:D.nbb(m)],s.nod[0,:,m]])@D.q[m] for m in range(D.M+1)],1)
def grid(c,Nt): return np.fft.irfft(np.pad(c,((0,0),(0,Nt//2+1-c.shape[1])))*Nt,n=Nt,axis=1)
def logW(r,k0=.08,n=24):  # W^-2 = n int_0^1 s^(n-1) exp(-2 k0 r s) ds
    x,w=np.polynomial.legendre.leggauss(60); s=(x+1)/2; w=w/2; r=np.atleast_1d(np.asarray(r,float)); m=2*k0*r; return -.5*(np.log(n*np.exp(np.outer(m,1-s)+ (n-1)*np.log(s)[None,:])@w)-m)

def wprime(r,k0=.08,n=24):  # (log W)' with W=Wc/sqrt(r), Wc=logW above; switched on linearly on 1<=r<=5 (min with .03(r-1))
    r=np.atleast_1d(np.asarray(r,float)); e=1e-4; d=(logW(r+e,k0,n)-logW(r-e,k0,n))/2/e-.5/r; return np.minimum(d,np.maximum(0,.03*(r-1)))
def logWp(r):   # integral of wprime from 1
    g=np.linspace(1,400,79801); f=wprime(g); I=np.r_[0,np.cumsum((f[1:]+f[:-1])/2*np.diff(g))]; return np.interp(np.atleast_1d(r),g,I)
