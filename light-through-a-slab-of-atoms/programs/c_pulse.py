# (A) Front: inverse Laplace transform of the exact 3-layer system at complex frequency. (B) A pulse with k a = 0.05 through 4096 layers, layer doubling at each frequency.
import importlib.util, os, sys, numpy as np
sp=importlib.util.spec_from_file_location('L',os.path.join(os.path.dirname(os.path.abspath(__file__)),'c_layers.py')); R=importlib.util.module_from_spec(sp); sp.loader.exec_module(R)
R.guard(); pi=np.pi
# ---- A: front
r0=0.1; M=3; wr=1.5; n2=2.25; bet=wr**2/(4*pi/(n2-1)+4*pi/3)
x,w=np.polynomial.legendre.leggauss(60); U=np.concatenate([[0],np.geomspace(1,400/r0,120)]); Ds=0.
for a,b in zip(U[:-1],U[1:]):
    u=(a+b)/2+(b-a)/2*x; Ds+=(b-a)/2*np.sum(w*0.5*u*u*R.gh(u*r0)**2)
N=int(60/r0/2/pi); n=np.arange(-N,N+1); X,Y=np.meshgrid(n,n); n2s=(X*X+Y*Y).ravel(); gx=(2*pi*X.ravel())**2; o=n2s>0
cls,inv=np.unique(n2s[o],return_inverse=True); mu=np.bincount(inv); sgx=np.bincount(inv,weights=gx[o]); G=2*pi*np.sqrt(cls); gg=R.gh(G*r0)**2; del X,Y,n2s,gx,o,inv
gam=0.3; dw=2*pi/60; om=(np.arange(int(500/dw))+0.5)*dw; T=np.empty(len(om),complex); z=np.arange(M)+.5
for i in range(0,len(om),40):
    W=om[i:i+40]+1j*gam; s=np.sqrt(G[None,:]**2-W[:,None]**2); f0=2*pi*gg*(mu*W[:,None]**2-sgx)/s
    c=[Ds+f0.sum(1)]+[(f0*np.exp(-s*d)).sum(1) for d in range(1,M)]
    for m,wv in enumerate(W):
        A=np.array([[c[abs(a-b)][m]+2j*pi*wv*np.exp(1j*wv*abs(a-b)) for a in range(M)] for b in range(M)]); al=bet/(wr**2-wv**2)
        p=np.linalg.solve(np.eye(M)/al-A,np.exp(1j*wv*z)); T[i+m]=1+2j*pi*wv*np.sum(p*np.exp(-1j*wv*z))
W=om+1j*gam; fh=2/(1-1j*W)**3; K0=2*pi*M*bet
print('A front: M=3, r0=0.1, K(0+)=2 pi M b^2 = %.4f ; high-frequency check -i w (1-T) at w=100,300,499:'%K0,['%.3f'%abs(W[int(q/dw)]*(1-T[int(q/dw)])) for q in (100,300,499)])
F=lambda u,h,d=dw: (h*np.exp(-1j*W*u)).sum().real*d/pi
print('  u<0: F =',['%.1e'%F(u,fh*T) for u in (-3.,-1.,-.3,-.05)],' vacuum f same grid',['%.1e'%F(u,fh) for u in (-1.,-.05)])
print('  u, F/f, linear law 1-K(0+)u/3:',' '.join('(%g, %.4f, %.4f)'%(u,F(u,fh*T)/F(u,fh),1-K0*u/3) for u in (.05,.1,.2,.4,1.,2.)))
print('  (n-1) l = 1.5, but at u = 0.3 the field is already F/f = %.4f'%(F(.3,fh*T)/F(.3,fh)))
# ---- B: pulse
r0=.05; k0=.05; wr=5*k0; y=(1.5**2-1)/(1.5**2+2); bet=y/(4*pi/3)*(wr**2-k0**2); j=12; M=2**j; tau=2500.; g=lambda t: np.where((t>0)&(t<1),np.exp(4-1/np.clip(t*(1-t),1e-9,None)),0.)
Tw=40000.; dw=2*pi/Tw; ks=k0+dw*np.arange(-int(.03/dw),int(.03/dw)+1); tt=(np.arange(4000)+.5)/4000; gv=g(tt)
gh_=np.array([np.sum(gv*np.exp(1j*(k-k0)*tau*tt))*tau/4000 for k in ks]); Tk=np.empty(len(ks),complex); Qk=np.empty(len(ks))
for i,k in enumerate(ks):
    L=R.Layer(k,0.,r0); ai=(wr**2-k*k)/bet; m,t,r=L.stack(ai,j); Tk[i]=t*np.exp(1j*k); Qk[i]=L.bloch(ai)*1.0
    if k==k0: be=ai-L.self.real
TT=Tk*np.exp(-1j*ks*M); i0=len(ks)//2; h=8; ng=(Qk[i0+h]-Qk[i0-h])/(2*h*dw); G2=np.max(np.abs(np.gradient(np.gradient(Qk,dw),dw)[3:-3])); rr=np.sin((Qk-ks)/2)/np.sin((Qk+ks)/2)
nLL=lambda k:(lambda a:np.sqrt((1+2*a)/(1-a)))(4*pi/3*bet/(wr**2-k*k)); ngLL=((k0+1e-4)*nLL(k0+1e-4)-(k0-1e-4)*nLL(k0-1e-4))/2e-4
u=np.arange(-4000.,16000.,5.); env=np.array([np.sum(gh_*TT*np.exp(-1j*(ks-k0)*v)) for v in u])*dw/2/pi; envin=np.array([np.sum(gh_*np.exp(-1j*(ks-k0)*v)) for v in u])*dw/2/pi
D=(ng-1)*M; main=(1-rr[i0]**2)*np.exp(1j*(Qk[i0]-k0)*M)*g((u-D)/tau); nm=lambda v:np.sqrt(np.sum(np.abs(v)**2)*5.)
fc=nm(envin); early=u<D+tau+.3*(2*ng*M-tau); cen=lambda v,s:np.sum(u[s]*np.abs(v[s])**2)/np.sum(np.abs(v[s])**2)
print('B pulse: k0 a=%.2f M=%d r0=%.2f n_a=%.5f n_LL=%.5f n_g=%.5f n_g(LL)=%.5f tau=%.0f'%(k0,M,r0,Qk[i0]/k0,nLL(k0),ng,ngLL,tau))
print('  delay measured (centre of |env|^2, before the echo) %.2f ; (n_g-1) l = %.2f ; with Lorentz-Lorenz n_g: %.2f'%(cen(env,early)-cen(envin,u>-1e9),D,(ngLL-1)*M))
print('  main amplitude: measured %.5f, 1-r^2 = %.5f'%(nm(env*early)/fc,1-rr[i0]**2),' env at u<-500: %.1e'%np.max(np.abs(env[u<-500])))
g1=np.gradient(gv,1/4000); g2=np.gradient(g1,1/4000); nn=lambda v:np.sqrt(np.mean(v**2)); sg=np.sin((Qk[i0]-k0)/2); eta=.1661/(be-.4143-8*pi*k0**2); eA=4*sg*eta*(1+rr[i0])/(1-rr[i0]-4*sg*eta)
b=[eA,G2*M/2/tau**2*nn(g2)/nn(gv),np.max(np.abs(np.gradient(rr**2,dw)))/tau*nn(g1)/nn(gv)]
print('  error |F-F_main| relative %.4f ; echo bound sup r^2 = %.4f ; error terms eps_A %.4f + dispersion %.4f + r1 %.4f'%(nm(env-main)/fc,np.max(rr**2),*b),'; before the echo %.4f'%(nm((env-main)*early)/fc))
print('RESULT ok, mem MB %.0f'%R.rss(100))
