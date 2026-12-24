# floating-point test, time integration of the full equations in a large box (pseudo-spectral, second order: SBDF2), pattern + localised or global noise, or uniform state + noise.  usage: evolve.py hl|hg|sl|sg|n T SEED HEIGHT [N]
import numpy as np,sys,time
a,c,d,S=16.,.6,1.07,301.
mode=sys.argv[1]; T=float(sys.argv[2]); r3=np.sqrt(3); mx,my=(4,7) if mode[0]=='h' or mode[0]=='n' else (4,7); LX=4*np.pi*mx; LY=4*np.pi/r3*my if mode[0]!='s' else 2*np.pi*8
nx=ny=int(sys.argv[5]) if len(sys.argv)>5 else 128; x=np.arange(nx)*LX/nx; y=np.arange(ny)*LY/ny; X,Y=np.meshgrid(x,y,indexing='ij'); kx=2*np.pi*np.fft.fftfreq(nx,LX/nx); ky=2*np.pi*np.fft.rfftfreq(ny,LY/ny); q=kx[:,None]**2+ky[None,:]**2; F=np.fft.rfft2; G=lambda z:np.fft.irfft2(z,(nx,ny)); g=np.random.default_rng(int(sys.argv[3]))
def run(u,v,T,dt,cb=None,every=1.):
    f=u*v/(1+u*u); Nu,Nv=F(a-4*f),F(S*(c*u-f)); U,V=F(u),F(v); U1=(U+dt*Nu)/(1+dt*(q+c)); V1=(V+dt*Nv)/(1+dt*S*d*q); n=int(round(T/dt)); ne=int(round(every/dt)); Du,Dv=1/(1.5+dt*(q+c)),1/(1.5+dt*S*d*q)
    for k in range(1,n+1):
        u,v=G(U1),G(V1); 
        if cb and k%ne==0: cb(k*dt,u,v)
        f=u*v/(1+u*u); Mu,Mv=F(a-4*f),F(S*(c*u-f)); U2=(2*U1-.5*U+dt*(2*Mu-Nu))*Du; V2=(2*V1-.5*V+dt*(2*Mv-Nv))*Dv; U,V,U1,V1,Nu,Nv=U1,V1,U2,V2,Mu,Mv
    return G(U1),G(V1)
def spec(u):
    P=abs(F(u-u.mean()))**2; k=np.sqrt(q); i=np.argsort(-P.ravel())[:6]; I=np.unravel_index(i,P.shape); return 'k_mean %.3f; top modes (k,angle,share) '%((k*P).sum()/P.sum())+' '.join('(%.3f,%.0f,%.2f)'%(k[p,r],np.degrees(np.arctan2(ky[r],kx[p])),P[p,r]/P.sum()) for p,r in zip(*I))
t0=time.time(); u0=16/3; v0=c*(1+u0**2); dt=4e-3
if mode[0]=='n':
    u=u0+.05*g.standard_normal((nx,ny)); v=v0+0*u; cb=lambda t,u,v: print('t %.0f u %.3f..%.3f %s'%(t,u.min(),u.max(),spec(u)),flush=True); run(u,v,T,dt,cb,T/6)
else:
    p=np.cos(X)+(np.cos(X/2+r3/2*Y)+np.cos(X/2-r3/2*Y) if mode[0]=='h' else 0); u=u0-1.*p*(1 if mode[0]=='h' else -3); v=v0+0*u; U,V=run(u,v,60.,dt); print('pattern: u %.4f..%.4f v %.3f..%.3f, step change %.1e'%(U.min(),U.max(),V.min(),V.max(),abs(run(U,V,.2,dt)[0]-U).max()))
    if mode[1]=='g': u,v=U+1.0*g.standard_normal((nx,ny)),V+1.0*g.standard_normal((nx,ny))
    else: b=np.exp(-((X-LX/2-.9)**2+(Y-LY/2-.7)**2)/8)*float(sys.argv[4]); u,v=np.maximum(U+b,.05),V-b
    Ux,Uy=G(1j*kx[:,None]*F(U)),G(1j*ky[None,:]*F(U)); Vx,Vy=G(1j*kx[:,None]*F(V)),G(1j*ky[None,:]*F(V))
    def cb(t,u,v):
        # distance to the best translate (Gauss-Newton shift)
        B=np.stack([Ux.ravel(),Uy.ravel()],1) if mode[0]=='h' else Ux.reshape(-1,1); w=(u-U).ravel(); s=np.linalg.lstsq(B,w,rcond=None)[0]; print('t %6.1f max|w| %.2e  t*max|w| %.3f  mean shift %s, rest max %.2e'%(t,abs(w).max(),t*abs(w).max(),np.round(s,5),abs(w-B@s).max()),flush=True)
    run(u,v,T,dt,cb,T/10)
print('RESULT %s time %.0f'%(mode,time.time()-t0))
