# Program B: the same equations as metal_a.py by direct quadrature on a sinh grid and a dispersion integral; no FFT. The lattice functions are computed in another way:
# N from the density of states of the square lattice (arithmetic-geometric mean), Phi by partial integration. Floating point; t = J = 1, Jc = .6.
import numpy as np, resource, sys, time
t0=time.time(); z3=1.2020569031595942
peak=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
def n2(x):                                           # square lattice, energies 2 sin k1 + 2 sin k2: K(k')/(2 pi^2), k = x/4
    x=np.maximum(np.abs(x),1e-9); a=np.ones_like(x); b=np.minimum(x/4,1.)
    for i in range(30): a,b=.5*(a+b),np.sqrt(a*b)
    return np.where(x<4,1/(4*np.pi*a),0.)
kz=(np.arange(40000)+.5)/40000*2*np.pi; v=np.linspace(0,1,201)
h=np.concatenate([np.linspace(0,1.9,200)[:-1],2-.1*(1-v[:-1])**2,2+.1*v**2,np.linspace(2.1,6,400)[1:]]); Nh=np.array([np.mean(n2(e+2*np.sin(kz))) for e in h]); Nh[-1]=0
c=np.concatenate([[0],np.cumsum(.5*(h[1:]*Nh[1:]+h[:-1]*Nh[:-1])*np.diff(h))]); Ph=(c[-1]-c)/3
ee=np.concatenate([-h[:0:-1],h]); N=np.concatenate([Nh[:0:-1],Nh]); P=np.concatenate([Ph[:0:-1],Ph]); N0,P0=Nh[0],Ph[0]; aN=np.diff(N)/np.diff(ee)
print('N_0(0)=%.6f Phi(0)=%.6f norm %.5f'%(N0,P0,np.sum(.5*(N[1:]+N[:-1])*np.diff(ee))))
f=lambda x:.5*(1-np.tanh(np.clip(x,-700,700)/2))
def F(z): z=z[:,None]; l=np.log(z-ee[None,:]); return np.sum((N[:-1]+aN*(z-ee[:-1]))*(l[:,:-1]-l[:,1:]),1)-np.sum(np.diff(N))
def grid(T,n,top): q=2*T; k=np.arcsinh(top/q); u=np.linspace(-1,1,n); x=q*np.sinh(k*u); return x,q*np.cosh(k*u)*k*(u[1]-u[0])
def KK(x,wx,g):                                      # real part of Sigma from Gamma
    d=x[:,None]-x[None,:]; np.fill_diagonal(d,1); q=(g[None,:]-g[:,None])/d; np.fill_diagonal(q,-np.gradient(g,x)); return q@wx/np.pi+g/np.pi*np.log((x-x[0]+1e-9)/(x[-1]-x+1e-9))
def conv(x,wx,a,b,at): return np.array([np.sum(wx*a*np.interp(y-x,x,b,left=0,right=0)) for y in at])
st=None
for T in (.1,.03,.015,.007,.003,.0015,.001):
    x,wx=grid(T,601,9.); fm=f(x/T); fp=1-fm
    A=np.exp(-x*x/2)/np.sqrt(2*np.pi) if st is None else np.interp(x*(st[0]/T),st[1],st[2])*np.sqrt(st[0]/T)*(abs(x)<4*T)+np.interp(x,st[1],st[2])*(abs(x)>=4*T)
    for it in range(400):
        B=conv(x,wx,A*fp,A*fp,x); G=np.pi*conv(x,wx,A*fp,B,x); G=G+G[::-1]; S=KK(x,wx,G)-1j*G; A2=-(1/(x-S+1e-9j)).imag/np.pi; d=np.max(abs(A2-A))/A.max(); A=.35*A2+.65*A
        if d<1e-6: break
    if d>1e-5: raise SystemExit('RESULT FAILED: no convergence')
    st=(T,x,A)
    if T not in (.1,.03,.003,.001): continue
    B=conv(x,wx,A*fp,A*fp,x); C=np.interp(x,ee,N,left=0,right=0); Jc=.6
    for ic in range(30):
        G=4*np.pi*Jc**2*conv(x,wx,B,C*fp,x); G=np.maximum(G+G[::-1],1e-12); re=KK(x,wx,G); C2=-F(x-re+1j*G).imag/np.pi; dc=np.max(abs(C2-C)); C=C2
        if dc<1e-7: break
    mf=1/(4*T*np.cosh(np.clip(x/T/2,-300,300))**2); ta=(np.arange(400)+.5)/400*np.pi-np.pi/2; X=x-re; k=2*np.sqrt(np.pi)*Jc**2*N0
    I=np.array([np.mean(np.interp(X[i]+G[i]*np.tan(ta),ee,P,left=0,right=0)*np.cos(ta)**2)/G[i] for i in range(len(x))]); g=lambda y: np.interp(y*T,x,G)/T
    print('DATA T=%g Jc=%g rho/T=%.4f limit %.4f | Gamma(0,2T,6T)/T=%.4f %.4f %.4f limit %.4f %.4f %.4f'%(T,Jc,1/np.sum(wx*mf*I)/T,8*np.pi**2.5/(7*z3)*Jc**2*N0/P0,g(0),g(2),g(6),2*k,2*k/np.tanh(1),6*k/np.tanh(3)),flush=True)
print('seconds %.0f peak MB %.0f'%(time.time()-t0,peak())); print('RESULT ok')
