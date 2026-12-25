# wave trains of the Barkley model (D_v=0): k^2 Q''+omega Q'+f(Q,V)=0, V=(1-omega d)^{-1}Q  (psi = k r + theta - omega t). floating point
import numpy as np, sys
def F(u,v,p): a,b,e=p; return u*(1-u)*(u-(v+b)/a)/e
def fu(u,v,p): a,b,e=p; return ((1-2*u)*(u-(v+b)/a)+u*(1-u))/e
def fv(u,v,p): a,b,e=p; return -u*(1-u)/(a*e)
def ops(N):
    m=np.fft.fftfreq(N,1/N); m[N//2]=0 if N%2==0 else m[N//2]
    E=np.eye(N); D=np.real(np.fft.ifft(1j*m[:,None]*np.fft.fft(E,axis=0),axis=0))
    m2=np.fft.fftfreq(N,1/N); D2=np.real(np.fft.ifft(-(m2**2)[:,None]*np.fft.fft(E,axis=0),axis=0)); return m,D,D2
def Kop(N,om):
    m=np.fft.fftfreq(N,1/N); m[N//2]=0; E=np.eye(N)
    return np.real(np.fft.ifft((1/(1-1j*om*m))[:,None]*np.fft.fft(E,axis=0),axis=0))
def dKop(N,om):
    m=np.fft.fftfreq(N,1/N); m[N//2]=0; E=np.eye(N)
    return np.real(np.fft.ifft((1j*m/(1-1j*om*m)**2)[:,None]*np.fft.fft(E,axis=0),axis=0))
def newton(Q,om,k,p,it=30):
    N=len(Q); m,D,D2=ops(N); ref=D@Q
    for i in range(it):
        K=Kop(N,om); V=K@Q; r=k*k*D2@Q+om*D@Q+F(Q,V,p)
        J=np.zeros((N+1,N+1)); J[:N,:N]=k*k*D2+om*D+np.diag(fu(Q,V,p))+fv(Q,V,p)[:,None]*K
        J[:N,N]=D@Q+fv(Q,V,p)*(dKop(N,om)@Q); J[N,:N]=ref
        s=np.linalg.solve(J,-np.append(r,0)); t=min(1,1.0/np.abs(s).max()); Q=Q+t*s[:N]; om+=t*s[N]
        if np.abs(s).max()<1e-11: return Q,om,True
    return Q,om,False
def ring(L,p,N=256,T=40):
    # time stepping on a ring of length L, pulse running to the left in x (so that u=Q(kx+omega t))? returns profile and omega
    a,b,e=p; h=L/N; x=np.arange(N)*h; u=((x>0.3*L)&(x<0.45*L))*1.0; v=((x>=0.45*L)&(x<0.8*L))*a/2
    dt=min(0.2*h*h,e/6); n=int(T/dt); ph=[]
    for i in range(n):
        f=F(u,v,p); u,v=u+dt*((np.roll(u,1)+np.roll(u,-1)-2*u)/h/h+f),v+dt*(u-v)
        if i>n*0.7 and i%50==0: ph.append((i*dt,np.angle(np.fft.fft(u)[1])))
    ph=np.array(ph); w=np.polyfit(ph[:,0],np.unwrap(ph[:,1]),1)[0]; return u,w
if __name__=="__main__":
    p=tuple(float(x) for x in sys.argv[1:4]); Ls=[float(x) for x in sys.argv[4].split(',')]; N=128
    u,w=ring(Ls[0],p,128); print('ring: L',Ls[0],'umax',u.max(),'omega',w)
    Q=u.copy(); om=abs(w)
    if w<0: Q=Q[::-1].copy()
    # time dependence: u=Q(psi - omega t): phase of mode 1 decreases for psi increasing => w<0 is Q(x-ct)
    if w<0: Q=u.copy()
    else: Q=u[::-1].copy()
    res=[]
    for L in Ls:
        k=2*np.pi/L; Q,om,ok=newton(Q,om,k,p)
        if not ok: print('L',L,'no convergence'); break
        e=1e-4; _,op,_=newton(Q,om,k+e,p); _,on,_=newton(Q,om,k-e,p); cg=(op-on)/2/e; w2=(op+on-2*om)/e/e
        m,D,D2=ops(N); K=Kop(N,om); V=K@Q; Nop=np.diag(fu(Q,V,p))+fv(Q,V,p)[:,None]*K
        B=lambda z: (k*k*D2+2*z*k*D+z*z*np.eye(N))+om*D+Nop
        U,S,Vt=np.linalg.svd(B(0)); ad=U[:,-1]; ze=Vt[-1]; proj=1/abs(ad@ze)
        # Floquet exponents mu: (mu+k d)^2+om d+N singular
        A0=k*k*D2+om*D+Nop; A1=2*k*D; Z=np.zeros((N,N)); C=np.block([[Z,np.eye(N)],[-A0,-A1]]); mu=np.linalg.eigvals(C)
        near=sorted(mu,key=lambda z:abs(z.real))[:7]
        def cap(ka): return max(np.linalg.svd(np.linalg.inv(B(1j*x-ka)),compute_uv=False)[0] for x in np.linspace(-np.pi*1.2/L*1,np.pi*1.2/L*1,41))
        fh=np.abs(np.fft.fft(Q))/N
        print('L %.2f om %.6f speed %.4f cg %.4f om2 %.3f proj %.2f sig2 %.3f sup|fu| %.1f sup|fv| %.1f'%(L,om,om/k,cg,w2,proj,S[-2],np.abs(fu(Q,V,p)).max(),np.abs(fv(Q,V,p)).max()),'modes<1e-3,1e-6:',(fh>1e-3).sum()//2,(fh>1e-6).sum()//2,'min u %.3f'%Q.min())
        print('   mu re:',' '.join('%.3f%+.2fi'%(z.real,z.imag) for z in near),' |B_k^-1| k=.1,.2,.3,.5: %.1f %.1f %.1f %.1f'%tuple(cap(x) for x in(.1,.2,.3,.5)))
