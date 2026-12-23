"""Floating point, no part of any proof: energy of a band-limited periodic state in one, two or three dimensions with a free triangular cell; the mean value is fixed, or free with a multiplier mu.
The grid has more than four times as many points as the largest index, so the cubic and quartic means are exact for the band-limited state: every value is the energy of a true state, up to rounding."""
import numpy as np
from scipy.fft import rfftn,irfftn
from scipy.optimize import minimize
class State:
    def __init__(s,kap,t,B0,N,K,hmax=None,mu=None,m0=0.):
        s.kap,s.t,s.mu,s.m0=kap,t,mu,m0;s.d=len(N);s.N=N;s.V=int(np.prod(N));B0=np.tril(np.array(B0,float));s.B0=B0
        ax=[np.round(np.fft.fftfreq(n)*n) for n in N[:-1]]+[np.arange(N[-1]//2+1)*1.];s.H=np.array(np.meshgrid(*ax,indexing='ij'))
        hm=[(n-1)//4 for n in N] if hmax is None else hmax
        k2=(np.tensordot(B0,s.H,1)**2).sum(0);M=k2<=K*K
        for i in range(s.d): M&=abs(s.H[i])<=hm[i]
        M[(0,)*s.d]=False;s.wt=np.where(s.H[-1]==0,1.,2.)*M;s.pre=M/np.sqrt(.5+kap*(1-k2)**2);s.pairs=int(s.wt.sum()/2);s.il=np.tril_indices(s.d);s.nb=len(s.il[0]);s.ax=tuple(range(s.d))
    def fields(s,z):
        B=np.zeros((s.d,s.d));B[s.il]=z[:s.nb];m=z[s.nb] if s.mu is not None else s.m0
        U=rfftn(z[-s.V:].reshape(s.N))*(s.pre/np.sqrt(s.V));return B,m,U,m+irfftn(U,s.N)*s.V
    def E(s,z):
        B,m,U,v=s.fields(z);k=np.tensordot(B,s.H,1);L=1-(k**2).sum(0);a=s.wt*(U.real**2+U.imag**2);kap,t=s.kap,s.t
        e=kap/2*(m*m+(a*L*L).sum())+(v*v*(t/2-v/6+v*v/24)).mean();df=v*(t-v/2+v*v/6);g=np.empty_like(z)
        g[:s.nb]=[-2*kap*(a*L*k[i]*s.H[j]).sum() for i,j in zip(*s.il)]
        if s.mu is not None: e+=s.mu*m;g[s.nb]=kap*m+df.mean()+s.mu
        g[-s.V:]=(irfftn(s.pre*(kap*L*L*U+rfftn(df)/s.V),s.N)*np.sqrt(s.V)).ravel();return e,g
    def start(s,v):
        U=rfftn(v)/s.V;W=np.where(s.pre>0,U/np.where(s.pre>0,s.pre,1),0);x=irfftn(W,s.N)*np.sqrt(s.V)
        return np.concatenate([s.B0[s.il],[v.mean()] if s.mu is not None else [],x.ravel()])
    def solve(s,z,it=600,tol=1e-7):
        r=minimize(s.E,z,jac=True,method='L-BFGS-B',options=dict(maxiter=it,maxfun=2*it,gtol=tol,ftol=1e-12));return r.fun,r.x
    def gradtest(s,z,rng):
        q=rng.normal(size=z.size);q[:s.nb]*=.1;h=1e-5;return (s.E(z+h*q)[0]-s.E(z-h*q)[0])/2/h,s.E(z)[1]@q
def coords(N,B):   # positions x with k.x = 2 pi h.s
    s=np.array(np.meshgrid(*[np.arange(n)/n for n in N],indexing='ij'));return np.tensordot(2*np.pi*np.linalg.inv(np.array(B,float)).T,s,1)
