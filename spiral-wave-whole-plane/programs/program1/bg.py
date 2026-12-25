# background spiral (floating point): U(r,theta) for all r: core from the difference solution, far field from the series
import numpy as np, sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from train import *; from spiral import disp; from kt import series2
from scipy.interpolate import CubicSpline, make_interp_spline
class BG:
    def __init__(s,f,rs=19.0,J=8,N=128):
        z=np.load(f); s.p=tuple(z['p']); s.om=float(z['om']); U=z['U']; h=float(z['h']); n=int(z['N']); k=float(z['k']); be=float(z['be']); r=(np.arange(len(U))+.5)*h
        s.n=n; s.N=N; r0=1.5; q=np.sqrt(r*r+r0*r0); s.phic=lambda r: k*(np.sqrt(r*r+r0*r0)-r0)+be*.5*np.log(1+r*r/r0/r0)
        F=np.fft.fft(U,axis=1)/n; s.mc=np.fft.fftfreq(n,1/n); s.mc[n//2]=0
        # even/odd continuation through r=0: U(-r,psi)=U(r,psi+pi)
        par=(-1.0)**np.abs(s.mc); rr=np.r_[-r[7::-1],r]; FF=np.vstack([F[7::-1]*par,F]); s.spl=make_interp_spline(rr,FF,k=7)
        s.Q,s.k,s.cg=disp(s.p,s.om,N=N); s.q,s.a,s.ad,s.B0,s.K=series2(s.Q,s.om,s.k,s.p,J); s.rs=rs; s.mq=np.fft.fftfreq(N,1/N); s.mq[N//2]=0
        s.qh=[np.fft.fft(x)/N for x in s.q]; s.t0=0.
        # phase alignment at rs
        A=s.modes_far(np.array([rs]),64)[0]; B=s.modes_core(np.array([rs]),64)[0]; m=np.arange(-64,65)
        d=lambda t: np.linalg.norm(A*np.exp(1j*m*t)-B); t=min(np.linspace(0,2*np.pi,4001),key=d)
        for w in(1e-3,1e-5,1e-7,1e-9): t=min(t+np.linspace(-2*w,2*w,81),key=d)
        s.t0=t; s.mis=d(t)
    def phis(s,r): 
        a=s.a; return a[0]*r+a[1]*np.log(r)-sum(a[j]*r**(1-j)/(j-1) for j in range(2,len(a)))
    def modes_far(s,r,M):   # theta-Fourier coefficients m=-M..M
        m=np.arange(-M,M+1); o=np.zeros((len(r),2*M+1),complex)
        for j,x in enumerate(s.qh): 
            c=np.where(np.abs(m)<s.N//2,x[m%s.N],0); o+=c[None,:]*(r**-float(j))[:,None]
        return o*np.exp(1j*m[None,:]*(s.phis(r)[:,None]+s.t0))
    def modes_core(s,r,M):
        m=np.arange(-M,M+1); G=s.spl(r); c=np.where(np.abs(m)<s.n//2,G[:,m%s.n],0); return c*np.exp(1j*m[None,:]*s.phic(r)[:,None])
    def modes(s,r,M):
        r=np.asarray(r,float); o=np.zeros((len(r),2*M+1),complex); c=r<s.rs
        if c.any(): o[c]=s.modes_core(r[c],M)
        if (~c).any(): o[~c]=s.modes_far(r[~c],M)
        return o
    def values(s,r,Nt,M=48):  # u,v on r x theta grid
        G=s.modes(r,M); m=np.arange(-M,M+1); th=2*np.pi*np.arange(Nt)/Nt; Ex=np.exp(1j*np.outer(m,th)); return np.real(G@Ex),np.real((G/(1-1j*s.om*m))@Ex)
