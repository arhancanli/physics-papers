# Plausibility test in the time domain, outside the proved range (k a = 0.3): every lateral harmonic is a field on a line with an exact light cone on the grid; four shells of G as form factor.
# usage: a_time.py NS M TAU [kink]  (NS grid points per layer, M layers, pulse length TAU)
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from guard import guard, mem
guard()
ns=int(sys.argv[1]) if len(sys.argv)>1 else 20; M=int(sys.argv[2]) if len(sys.argv)>2 else 200; tau=float(sys.argv[3]) if len(sys.argv)>3 else 90.; w0=0.3
h=1.0/ns; tp=2*np.pi
# x-polarisation, normal incidence; symmetric classes: (|G|,G_x^2,multiplicity)
sh=[(0.,0.,1),(tp,tp**2,2),(tp,0.,2),(tp*2**.5,tp**2,4)]; gg=[1.,.98,.98,.96]
D=4.5168+tp*sum(mu*g*g*Gx/G for (G,Gx,mu),g in zip(sh[1:],gg[1:])) # so that the static in-plane sum is 4.5168
n2=2.25; wr=1.5; ainv0=4*np.pi/(n2-1)+4*np.pi/3; beta=wr*wr/ainv0
pad=30; L=M+2*pad; nz=L*ns+1; iz=[(pad*ns+m*ns+ns//2) for m in range(M)]; iz=np.array(iz)
kink=len(sys.argv)>4
f=lambda t: np.where((t>0)&(t<tau),np.sin(np.pi*t/tau)**2*np.cos(w0*(t-tau/2)),0.) if kink else np.where((t>0)&(t<tau),np.exp(4-1/np.clip(t/tau*(1-t/tau),1e-9,None))*np.cos(w0*(t-tau/2)),0.)
z=np.arange(nz)*h-pad       # slab occupies 0<z<M
T=M*1.8+tau*2.2+2*pad; nt=int(T/h)
# E_G = -dA_G/dt + G_x^2 Phi_G,  (d_t^2-d_z^2+G^2)A = 4 pi g p' delta,  (..)Phi = -4 pi g p delta ; central differences, local implicit solve for p (stable, light cone of the grid exact)
A=[np.zeros(nz) for _ in sh]; Ao=[np.zeros(nz) for _ in sh]; Ph=[np.zeros(nz) for _ in sh]; Pho=[np.zeros(nz) for _ in sh]
t0=0.; zm=z[iz]; y=np.zeros(M); yo=np.zeros(M); rec=np.zeros(nt); ts=np.zeros(nt); izr=nz-1-ns; zr=z[izr]
cm=lambda G: 1/np.cosh(G*h)   # mass term chosen so that static fields decay exactly as e^{-G|z|} on the grid
sg=sum(mu*g*g for (G,Gx,mu),g in zip(sh,gg))
for n in range(nt):
    t=t0+n*h; F=D*y+f(t-zm); pre=[]
    for j,((G,Gx,mu),g) in enumerate(zip(sh,gg)):
        q=np.empty(nz); q[1:-1]=cm(G)*(A[j][2:]+A[j][:-2])-Ao[j][1:-1]
        q[0]=A[j][1] if j==0 else 0.; q[-1]=A[j][-2] if j==0 else 0.
        pre.append(q); F=F-mu*g*(q[iz]-Ao[j][iz])/(2*h)
        if Gx: F=F+mu*g*Gx*Ph[j][iz]
    c=h*beta*np.pi*sg
    yn=(2*y-yo+h*h*(beta*F-wr*wr*y)+c*yo)/(1+c); v=(yn-yo)/(2*h)
    for j,((G,Gx,mu),g) in enumerate(zip(sh,gg)):
        q=pre[j]; q[iz]+=4*np.pi*g*h*v
        if j==0: rec[n]=float(f(np.array(t-zr)))-(q[izr]-Ao[0][izr])/(2*h); ts[n]=t-zr
        Ao[j]=A[j]; A[j]=q
        if Gx:
            q=np.zeros(nz); q[1:-1]=cm(G)*(Ph[j][2:]+Ph[j][:-2])-Pho[j][1:-1]; q[iz]-=4*np.pi*g*h*y*np.tanh(G*h)/(G*h); Pho[j]=Ph[j]; Ph[j]=q
    yo,y=y,yn
# rec(u) as function of retarded time u=t-z: vacuum would give f(u)
front=np.max(np.abs(rec[ts<-1e-9])) if np.any(ts<-1e-9) else 0.
# frequency formula
Nf=2**int(np.ceil(np.log2(4*T/h))); om=2*np.pi*np.fft.rfftfreq(Nf,h); u=np.arange(Nf)*h
Fh=np.fft.rfft(f(u)); band=(om>1e-6)&(om<0.9); tau0=np.zeros(len(om),complex)
def Qof(k):
    ainv=(wr*wr-k*k)/beta; lo,hi=k.copy(),np.full_like(k,2.8)
    def fn(Q):
        J=np.full_like(k,D)
        for (G,Gx,mu),g in zip(sh[1:],gg[1:]):
            s=np.sqrt(G*G-k*k); J+=tp*mu*g*g*(k*k-Gx)/s*np.sinh(s)/(np.cosh(s)-np.cos(Q))
        return (ainv-J)*(np.cos(k)-np.cos(Q))-tp*k*np.sin(k)
    for _ in range(60):
        mid=(lo+hi)/2; p=fn(mid)>0; hi=np.where(p,mid,hi); lo=np.where(p,lo,mid)
    return (lo+hi)/2
k=om[band]; Q=Qof(k); r=np.sin((Q-k)/2)/np.sin((Q+k)/2); e=np.exp(1j*Q*M); tau0[band]=np.conj((e*(1-r*r)/(1-r*r*e*e))*np.exp(-1j*k*M))
pred=np.fft.irfft(Fh*tau0,Nf); uu=ts; ok=uu>=0; pr=np.interp(uu[ok],u,pred); re=rec[ok]
nrm=np.sqrt(h*np.sum(f(u)**2)); kk=np.array([w0-1e-4,w0,w0+1e-4]); QQ=Qof(kk); ng=(QQ[2]-QQ[0])/2e-4; na=QQ[1]/w0
nLL=np.sqrt(1+4*np.pi/((wr*wr-w0*w0)/beta-4*np.pi/3))
env=re**2; early=uu[ok]<(ng-1)*M+tau+0.5*(2*ng*M-tau) # before the echo
cen=np.sum(uu[ok][early]*env[early])/np.sum(env[early]); cin=np.sum(u*f(u)**2)/np.sum(f(u)**2)
print('ns',ns,'M',M,'tau',tau,'k0',w0,'n_a %.5f n_LL %.5f n_g %.5f'%(na,nLL,ng))
print('front: max |E_tr| for t-z<0: %.3e ; |E_tr| exceeds 1e-12 of its maximum from u=%.3f'%(front,uu[ok][np.argmax(np.abs(re)>1e-12*np.max(np.abs(re)))]))
if not kink: print('delay measured %.4f  (n_g-1) l = %.4f ; pulse length %.1f'%(cen-cin,(ng-1)*M,tau))
print('L2 error of formula tau0 / input norm %.3e ; (k0 a)=%.2f ; energy out/in %.4f (1-r^2)^2 %.4f'%(np.sqrt(h*np.sum((re-pr)**2))/nrm,w0,h*np.sum(env)/nrm**2,(1-((na-1)/(na+1))**2)**2))
if kink:
    for u0 in (0.02,0.05,0.1,0.25,0.5,1.,2.,4.,8.):
        i=int(np.argmin(np.abs(ts-u0))); K0=2*np.pi*M*beta
        print('u=%.2f  E_tr/F_vac = %.4f   linear law 1-K(0)u/3 = %.4f'%(ts[i],rec[i]/f(np.array(ts[i])),1-K0*ts[i]/3))
print('RESULT %s, mem %.0f MB'%('ok' if front==0. else 'BAD',mem()))
