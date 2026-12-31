# Program A: the equations of the limit K = infinity on a uniform frequency grid, by FFT. Floating point; t = J = 1.
# bath: Sigma = J^2 G^3; electrons: Sigma_c = 4 Jc^2 G_f^2 G_c on the cubic lattice at half filling; rho at omega = 0. Prediction: rho/T -> A, Gamma(xT)/T -> kappa x coth(x/2).
import numpy as np, resource, sys, time
t0=time.time(); z3=1.2020569031595942; bad=0
peak=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
trap=lambda y,x: float(np.sum((y[1:]+y[:-1])*np.diff(x))/2)
# density of states N and transport function P = int (2t cos k)^2 delta(e - eps(k)), as Fourier integrals of Bessel functions
s=np.linspace(0,400,20001); ds=s[1]-s[0]; th=(np.arange(1000)+.5)*np.pi/1000
def bes(x,w):
    r=np.zeros_like(x)
    for a in range(0,len(x),1000): r[a:a+1000]=(np.cos(np.outer(x[a:a+1000],np.cos(th)))*w).mean(1)
    return r
j0=bes(2*s,1.); js=bes(2*s,np.sin(th)**2); win=np.cos(np.pi*s/800)**2; ee=np.linspace(-7,7,1401)
ft=lambda g: np.array([np.sum((g*win*np.cos(e*s))[1:])+.5*g[0] for e in ee])*ds/np.pi
N=ft(j0**3); P=ft(4*j0**2*js); N0=np.interp(0,ee,N); P0=np.interp(0,ee,P); de=ee[1]-ee[0]; aN=np.diff(N)/de
print('N_0(0)=%.6f Phi(0)=%.6f norm %.5f int Phi %.5f (exact 1, 2)'%(N0,P0,trap(N,ee),trap(P,ee)))
f=lambda x:.5*(1-np.tanh(np.clip(x,-700,700)/2))
def F(z):                                            # int N(e)/(z-e) de, N piecewise linear
    o=np.empty(len(z),complex)
    for a in range(0,len(z),300):
        q=z[a:a+300][:,None]; l=np.log(q-ee[None,:]); o[a:a+300]=np.sum((N[:-1]+aN*(q-ee[:-1]))*(l[:,:-1]-l[:,1:]),1)-np.sum(aN*de)
    return o
prev=None; W=12.
def run(T,Jcs,n,onelevel=False):
    global prev,bad
    w=(np.arange(n)-n//2)*(2*W/n); dw=w[1]-w[0]; dt=np.pi/W; tm=np.rint(np.fft.fftfreq(n)*n)*dt; pos=(tm>0)*1.; pos[0]=.5; ph=np.exp(-1j*tm*w[0])
    tr=lambda a: np.fft.fft(a)*dw*ph; inv=lambda R: -1j*dt*n*np.fft.ifft(R*pos/ph); fm=f(w/T); fp=1-fm; it=0
    if onelevel: A=2*np.sqrt(np.maximum(1-w*w,0))/np.pi       # level 1 above a free top: Sigma = J^2 G/4, a semicircle
    else:
        A=np.exp(-w*w/2)/np.sqrt(2*np.pi)
        if prev is not None: T0,w0,A0=prev; q=T0/T; A=np.where(abs(w)<4*T,np.sqrt(q)*np.interp(w*q,w0,A0),np.interp(w,w0,A0))
        for it in range(1500):
            S=inv(tr(A*fp)**3+tr(A*fm)**3); A2=np.maximum(-(1/(w-S+1e-9j)).imag/np.pi,0); d=np.max(abs(A2-A))/A.max()
            A=.35*A2+.65*A; A=.5*(A+np.roll(A[::-1],1))      # keep the spectrum even: the class in which the solution is unique
            if d<1e-7: break
        if d>1e-6: print('FAIL  T=%g not converged'%T); bad+=1; return
        prev=(T,w,A)
    k1=tr(A*fp)**2; k2=tr(A*fm)**2; mu=A/(2*np.cosh(np.clip(w/T/2,-300,300)))
    m2=16*np.sum(np.abs(np.fft.ifft(np.abs(np.fft.fft(np.fft.ifftshift(mu)))**2)*dw)**2)*dw/T
    c0=4*T; x=np.sinh(np.linspace(-1,1,501)*np.arcsinh(9/c0))*c0
    for Jc in Jcs:
        C=np.interp(w,ee,N,left=0,right=0)
        for ic in range(40):
            S=inv(4*Jc**2*(k1*tr(C*fp)+k2*tr(C*fm))); Sx=np.interp(x,w,S.real)+1j*np.minimum(np.interp(x,w,S.imag),-1e-12)
            c=np.maximum(-F(x-Sx).imag/np.pi,0); C2=np.interp(w,x,c,left=0,right=0); dc=np.max(abs(C2-C)); C=C2
            if dc<1e-7: break
        G=-Sx.imag; X=x-Sx.real; mf=1/(4*T*np.cosh(np.clip(x/T/2,-300,300))**2); ta=(np.arange(400)+.5)/400*np.pi-np.pi/2
        I=np.array([np.mean(np.interp(X[i]+G[i]*np.tan(ta),ee,P,left=0,right=0)*np.cos(ta)**2)/G[i] for i in range(len(x))])
        k=2*np.sqrt(np.pi)*Jc**2*N0; g=lambda y: np.interp(y*T,x,G)/T; sl=-(np.interp(T,w,S.real)-np.interp(-T,w,S.real))/2/T
        print('%s T=%g Jc=%g rho/T=%.4f limit %.4f | Gamma(0,2T,6T)/T=%.4f %.4f %.4f limit %.4f %.4f %.4f | slope %.4f | m2 %.4f'%('ONELEVEL' if onelevel else 'DATA',T,Jc,1/trap(mf*I,x)/T,8*np.pi**2.5/(7*z3)*Jc**2*N0/P0,g(0),g(2),g(6),2*k,2*k/np.tanh(1),6*k/np.tanh(3),sl,m2),flush=True)
for T,n in ((.2,2**14),(.1,2**14),(.05,2**15),(.03,2**15),(.02,2**16),(.01,2**16),(.006,2**17),(.003,2**17),(.0017,2**18),(.001,2**18)): run(T,(.3,.6),n)
for T,n in ((.1,2**14),(.01,2**16)): run(T,(.6,),n,True)
print('seconds %.0f peak MB %.0f'%(time.time()-t0,peak())); print('RESULT ok' if not bad else 'RESULT FAILED %d'%bad)
