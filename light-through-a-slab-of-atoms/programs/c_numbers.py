# Front law for weakly bound atoms, F/f = 1 - K(0+) u/3 for f = u^2; polarisabilities; the 1 mm example.
import importlib.util, os, sys, numpy as np
sp=importlib.util.spec_from_file_location('L',os.path.join(os.path.dirname(os.path.abspath(__file__)),'c_layers.py')); R=importlib.util.module_from_spec(sp); sp.loader.exec_module(R); R.guard(); pi=np.pi
r0=.1; x,w=np.polynomial.legendre.leggauss(60); U=np.concatenate([[0],np.geomspace(1,400/r0,120)]); Ds=0.
for a,b in zip(U[:-1],U[1:]):
    u=(a+b)/2+(b-a)/2*x; Ds+=(b-a)/2*np.sum(w*0.5*u*u*R.gh(u*r0)**2)
N=int(60/r0/2/pi); n=np.arange(-N,N+1); X,Y=np.meshgrid(n,n); n2=(X*X+Y*Y).ravel(); gx=(2*pi*X.ravel())**2; o=n2>0
cls,inv=np.unique(n2[o],return_inverse=True); mu=np.bincount(inv); sgx=np.bincount(inv,weights=gx[o]); G=2*pi*np.sqrt(cls); gg=R.gh(G*r0)**2; del X,Y,n2,gx,o,inv
gam=.3; dw=2*pi/60; W=(np.arange(int(300/dw))+.5)*dw+1j*gam
for M,bet,wr in ((3,1e-3,.05),(8,1e-3,.05)):
    z=np.arange(M)+.5; T=np.empty(len(W),complex)
    for i in range(0,len(W),40):
        V=W[i:i+40]; s=np.sqrt(G[None,:]**2-V[:,None]**2); f0=2*pi*gg*(mu*V[:,None]**2-sgx)/s; c=[Ds+f0.sum(1)]+[(f0*np.exp(-s*d)).sum(1) for d in range(1,M)]
        for m,v in enumerate(V):
            A=np.array([[c[abs(a-b)][m]+2j*pi*v*np.exp(1j*v*abs(a-b)) for a in range(M)] for b in range(M)]); p=np.linalg.solve(np.eye(M)*(wr**2-v*v)/bet-A,np.exp(1j*v*z)); T[i+m]=1+2j*pi*v*np.sum(p*np.exp(-1j*v*z))
    D=lambda u:(2/(-1j*W)**3*(1-T)*np.exp(-1j*W*u)).sum().real*dw/pi     # f - F
    print('M',M,'K(0+)=%.5f'%(2*pi*M*bet),' 3(1-F/f)/u at u=.1,.2,.4,.8:',['%.5f'%(3*D(u)/u**3) for u in (.1,.2,.4,.8)],' u=-.1: %.1e'%D(-.1))
print('--- polarisability per atom for simple cubic spacing a (alpha in A^3), n^2=(1+2y)/(1-y), y=4 pi alpha/(3 a^3)')
for nn in (1.3,1.333,1.46,1.5): y=(nn**2-1)/(nn**2+2); print('  n=%.3f alpha/a^3=%.4f  a=2.5,3.0,3.5 A: alpha = %s A^3'%(nn,y*3/4/pi,', '.join('%.2f'%(y*3/4/pi*a**3) for a in (2.5,3.,3.5))))
print('  water molecule: a=(18.015/6.022e23/0.998)^(1/3) = %.3f A, alpha 1.45 A^3 -> n = %.3f'%((lambda v:(v**(1/3)*1e8,(lambda y:np.sqrt((1+2*y)/(1-y)))(4*pi/3*1.45e-24/v)))(18.015/6.022e23/.998)))
a=.3e-9; c=2.99792458e8; k0=2*pi*a/500e-9; wr=2*pi*a/100e-9; r0=.05; y=(1.5**2-1)/(1.5**2+2); bet=y*3/4/pi*(wr**2-k0**2); M=1e-3/a
def Q(k): return R.Layer(k,0.,r0).bloch((wr**2-k*k)/bet)
nL=lambda k:(lambda y:np.sqrt((1+2*y)/(1-y)))(4*pi/3*bet/(wr**2-k*k))
h=.05*k0; q=[Q(k0+j*h) for j in (-1,0,1)]; ng=(q[2]-q[0])/2/h; ngL=((k0+h)*nL(k0+h)-(k0-h)*nL(k0-h))/2/h
print('--- 1 mm, 500 nm, a=0.3 nm: k0 a=%.5f n_a=%.6f n_g=%.5f n_g(LL)=%.5f delay %.4f ps (LL %.4f ps); phase (n_a-n_LL) k l = %.2f rad; free flight l/c = %.3f ps'%(k0,q[1]/k0,ng,ngL,(ng-1)*1e-3/c*1e12,(ngL-1)*1e-3/c*1e12,(q[1]-k0*nL(k0))*M,1e-3/c*1e12))
for ne,lab in ((bet*M*2*pi,'one resonance at 100 nm, n=1.5'),): print('  1/K(0+) = %.2e s for %s'%(a/c/ne,lab))
wp2=30/(60.08/6.022e23/2.2*1e-6)*(1.602e-19)**2/(8.854e-12*9.109e-31); t=2*c/(wp2*1e-3); print('  silica, all 30 electrons per SiO2: 1/K(0+) = 2c/(wp^2 l) = %.1e s; c*t = %.1e m; hbar/t = %.0f keV'%(t,c*t,1.0546e-34/t/1.602e-16))
print('  k a <= 0.1 means wavelength >= %.0f nm for a=0.3 nm'%(2*pi*.3/.1)); print('RESULT ok, mem MB %.0f'%R.rss(100))
