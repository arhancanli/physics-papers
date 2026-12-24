"""Floating point only, nothing here is a proof: growing modes with m arms of the same disc for m = 0,1,2,3,4 and other cut-outs N.
python modes.py count M N Y0      winding number of det(1-M(omega)) on the rectangle -1 <= Re omega <= m+2, Y0 <= Im omega <= 3 (m=0: -3..3)
python modes.py root M N RE IM    root near RE + i IM on two grids, share of the leading waves
python modes.py shape OUT.npz     mode m=2, N=4: coefficients of the potential for the picture"""
import numpy as np, sys, time
from scipy.special import loggamma
def K(al,m):
    z=0.5*(m+0.5+1j*al); w=0.5*(m+1.5+1j*al)
    return 0.5*np.exp(2*(loggamma(z).real-loggamma(w).real))
class Disc:
    def __init__(s,m=2,q=6.,N=4,h=0.25,A=20.,L=20,na=24,amax=1.8,npsi=512):
        s.m,s.q,s.N,s.h,s.L=m,q,N,h,L; g=s.g=q+1
        n=int(round(A/h)); s.al=np.arange(-n,n+1)*h; s.n=n; s.sK=np.sqrt(K(s.al,m))
        from math import lgamma,exp,log,pi
        s.C=1/np.exp(g/2+0.5*log(2*pi/g)-log(2)+0.5*(q+1)*log(2/g)+lgamma((q+1)/2))
        x,w=np.polynomial.legendre.leggauss(na); a=0.5*amax*(x+1); w=0.5*amax*w
        psi=(np.arange(npsi)+0.0)*2*np.pi/npsi; z=np.sin(psi)
        k=np.fft.fftfreq(npsi,1/npsi); 
        def anti(f):
            fh=np.fft.fft(f)/npsi; mean=fh[0].real; gg=np.zeros_like(fh); nz=(k!=0); gg[nz]=fh[nz]/(1j*k[nz]); gg[npsi//2]=0
            p=np.fft.ifft(gg*npsi).real; return mean,p-p[0]
        s.nu=[];s.Q=[];s.w=[]
        for ai,wi in zip(a,w):
            c=0.5*np.log(np.sinh(2*ai)/(2*ai)); 
            num=2/ai*(1/np.tanh(2*ai)-z-np.exp(-2*ai*z)/np.sinh(2*ai)); den=1-z*z
            G2=np.where(den>1e-6,num/np.where(den>1e-6,den,1),0)
            for zz in (1.,-1.):
                i=(den<=1e-6)&(z*zz>0); G2[i]=(2/ai)*(-1+2*ai*np.exp(-2*ai*zz)/np.sinh(2*ai))/(-2*zz)
            Gs=np.sqrt(G2); y=c+ai*z
            ms,ps=anti(np.exp(y)/Gs); mt,pt=anti(np.exp(-y)/Gs)
            kap=1/ms; Om=mt/ms
            chi=psi+kap*ps; dth=(mt*psi+pt)-Om*(ms*psi+ps); chip=kap*np.exp(y)/Gs
            U2=2*c+2*ai/np.tanh(2*ai)-1; dU2=4/np.tanh(2*ai)-1/ai-4*ai/np.sinh(2*ai)**2
            s.w.append(wi*0.5*dU2*np.exp(-g*U2/2)/kap)
            ls=np.arange(-L,L+1); s.nu.append(ls*kap+m*Om)
            El=np.exp(-1j*np.outer(ls,chi)); Ea=np.exp(np.outer(y,-0.5+1j*s.al))*(np.exp(1j*m*dth)*chip/npsi)[:,None]
            s.Q.append(El@Ea)
        s.a=a; s.t=np.arange(-12,36,0.04); s.dt=0.04
        s.eta=np.arange(-2*n,2*n+1)*h; s.Et=np.exp(1j*np.outer(s.t,s.eta))*s.dt
        xN=1/(1+np.exp(-N*s.t)); s.H=xN; s.Hp=N*xN*(1-xN); s.x=np.exp(s.t)
        i=np.arange(2*n+1); s.idx=(i[None,:]-i[:,None])+2*n   # M[b,a]: eta=al_a-al_b
    def M(s,om):
        nn=2*s.n+1; M=np.zeros((nn,nn),complex)
        for nu,Q,w in zip(s.nu,s.Q,s.w):
            D=((s.m*s.q-s.g*nu)[:,None]*s.H+s.m*s.Hp)/(nu[:,None]-om*s.x); F=D@s.Et
            keep=np.abs(Q).max(1)>1e-9
            for l in np.nonzero(keep)[0]: M+=w*(Q[l].conj()[:,None]*Q[l][None,:])*F[l][s.idx]
        return -s.C*s.h*M*s.sK[:,None]*s.sK[None,:]
    def det(s,om): return np.linalg.det(np.eye(2*s.n+1)-s.M(om))

import cmath, os
from math import pi
def setup(m,N,h,A,L,na,npsi): return Disc(m=m,N=N,q=6.,h=h,A=A,L=L,na=na,amax=1.9,npsi=npsi)
def matrix(d,om):      # argument of x turned to the middle of the allowed sector
    ph=cmath.phase(om); lo=max(-pi/d.N,-ph); hi=min(pi/d.N,pi-ph); d.th=(lo+hi)/2; x=np.exp(d.t+1j*d.th); xN=x**d.N; d.x=x; d.H=xN/(1+xN); d.Hp=d.N*xN/(1+xN)**2; return d.M(om)
def det(d,om): M=matrix(d,om); return np.linalg.det(np.eye(len(M))-M)
def root(d,z):
    a,b=z,z*(1+1e-3); fa,fb=det(d,a),det(d,b)
    for _ in range(14):
        c=b-fb*(b-a)/(fb-fa); a,fa,b=b,fb,c; fb=det(d,b)
        if abs(b-a)<1e-9: break
    return b
if __name__=='__main__':
    mode=sys.argv[1]; t0=time.time()
    if mode=='count':
        m,N,y0=int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]); d=setup(m,N,.5,18.,60,40,512); cache={}
        def D(o):
            if o not in cache: cache[o]=det(d,o)
            return cache[o]
        def seg(a,b,k=0):
            r=cmath.phase(D(b)/D(a))
            if abs(r)>.8 and k<9: c=(a+b)/2; return seg(a,c,k+1)+seg(c,b,k+1)
            return r
        x0,x1=(-3.,3.) if m==0 else (-1.,m+2.); y1=3.; nx,ny=40,16; X=[x0]
        while X[-1]<x1-1e-9: X.append(min(x1,X[-1]+.12*max(abs(X[-1]),2*y0)))      # steps proportional to |omega|
        P=[complex(x,y0) for x in X[:-1]]+[complex(x1,y0+(y1-y0)*i/ny) for i in range(ny)]+[complex(x1-(x1-x0)*i/nx,y1) for i in range(nx)]+[complex(x0,y1-(y1-y0)*i/ny) for i in range(ny)]; P.append(P[0]); w=sum(seg(a,b) for a,b in zip(P[:-1],P[1:]))/(2*pi)
        print('RESULT floating point: m %d N %d growing modes with growth rate > %g in the rectangle: %.4f (%d evaluations, %.0fs) OK'%(m,N,y0,w,len(cache),time.time()-t0))
    if mode=='root':
        m,N=int(sys.argv[2]),int(sys.argv[3]); z=complex(float(sys.argv[4]),float(sys.argv[5])); r=[]
        for h,A,L,na in ((.25,24.,60,40),(.2,30.,80,48)):
            d=setup(m,N,h,A,L,na,1024); z=root(d,z); r.append(z)
        M=matrix(d,z); ev,V=np.linalg.eig(M); j=np.argmin(abs(ev-1)); p=np.abs(V[:,j]*np.exp(d.th*d.al))**2
        print('RESULT floating point: m %d N %d omega %.6f %+.6fi (other grid %.6f %+.6fi) pattern speed %s growth %.6f leading share %.5f peak wave number %.2f (%.0fs) OK'%(m,N,z.real,z.imag,r[0].real,r[0].imag,'%.6f'%(z.real/m) if m else '-',z.imag,p[d.al<0].sum()/p.sum(),d.al[p.argmax()],time.time()-t0))
    if mode=='shape':
        d=setup(2,4,.125,24.,80,48,1024); z=root(d,.878886+.127205j); M=matrix(d,z); ev,V=np.linalg.eig(M); j=np.argmin(abs(ev-1)); a0=V[:,j]*np.exp(d.th*d.al); np.savez(sys.argv[2],alpha=d.al,b=a0*np.sqrt(K(d.al,2)),A=a0/np.sqrt(K(d.al,2)),omega=z)
        print('RESULT floating point: shape omega %.8f %+.8fi (%.0fs) OK'%(z.real,z.imag,time.time()-t0))
