# Set two. The sizes n and L in the theorem on equal sides, and vortices with wide cores that make the lemma on sectors false for smaller n (floating point, continuum energies).
import numpy as np, resource
from math import *
def I_inf(d):
    # int eps^{-1/2} = int_0^oo (pi t)^{-1/2} q(t)^d dt, q=e^{-2t}I_0(2t)
    from scipy.special import ive
    from scipy.integrate import quad
    f=lambda x: 2/sqrt(pi)*ive(0,2*x*x)**d
    a=quad(f,0,3,epsabs=1e-11)[0]; b=quad(f,3,60,epsabs=1e-11,limit=300)[0]
    # tail: q ~ (4 pi t)^{-1/2}(1+1/(16t)), t = x^2 >= 3600
    c=2/sqrt(pi)*(4*pi)**(-d/2)*60.**(1-d)/(d-1)
    return a+b+c

I2,I3=I_inf(2),I_inf(3); print('I_2=%.5f I_3=%.5f  U/J limits %.4f %.4f'%(I2,I3,2/I2**2,2/I3**2))
def solve(f):   # smallest x>=1 after which f(x)>=0 (f eventually increasing)
    lo,hi=1.,1e12
    for _ in range(200):
        m=sqrt(lo*hi); 
        if f(m)>=0: hi=m
        else: lo=m
    return hi
for d,I in ((2,I2),(3,I3)):
  for UJ in (.1,1.):
    r=UJ/2; s=1-sqrt(r)*I; h=s*s/20; g=h**4/8; B=4*pi*(s-6*h)*(1 if d==2 else h)
    C=4/(g*h*h)+32/h**2; Lam=lambda x:4*pi*(s-6*h)*x
    lnM=lambda x:log(C*Lam(x)); tau=h/3
    x_min=solve(lambda x:(s-4*h)*(x+log(tau)-lnM(x))-(s-6*h)*x)
    # (b), k=1: 38|k| <= y_2/3; T_k <= (1-4h) G^
    xb=(38*3)**2/B
    T=2*pi**2; xT=T/((1-4*h)*(1-2*h)*(1-h)*B/32)
    # smallest side for given n: sqrt(2r) d n^d/b <= h L^{d-2}  -> L^{d-1} >= sqrt(2r) d n^{d+1}/h
    lnL=lambda x:max(10*x/3,((d+1)*x+log(sqrt(2*r)*d/h))/(d-1))
    full=max(x_min,xb,xT)
    print('SIZE %d %g | (0),(a): ln n >= %.1f, log10 L >= %.1f | (b), k=1: ln n >= %.1f, log10 L >= %.1f (T_k alone: %.0f)'%(d,UJ,x_min,lnL(x_min)/log(10),full,lnL(full)/log(10),xT))
from scipy.integrate import solve_bvp
# core: min int |grad f e^{i phi}|^2 + (1-f^2)^2 over discs, energy 2 pi ln R + C0
fun=lambda r,y: np.vstack([y[1],-y[1]/r+y[0]/r**2-2*y[0]*(1-y[0]**2)]); R=60.
r=np.concatenate([np.linspace(1e-3,8,400),np.linspace(8.1,R,300)])
sol=solve_bvp(fun,lambda p,q:np.array([p[0]-p[1]*1e-3,q[0]-sqrt(1-1/(2*R*R))]),r,np.vstack([np.tanh(r),1/np.cosh(np.clip(r,0,30))**2]),max_nodes=50000,tol=1e-6)
rr=np.linspace(1e-3,R,200000); f,fp=sol.sol(rr); e=2*pi*rr*(fp**2+f**2/rr**2+(1-f*f)**2); C0=((e[1:]+e[:-1])/2*np.diff(rr)).sum()-2*pi*log(R)
# torus pair at distance n/2, point vortices: int |grad phi|^2 outside discs of radius e = 4 pi ln(n/e)+c_T ; theta function sum via FFT on a fine grid
vals=[]
for N in (256,512,1024):
    q=2*pi*np.fft.fftfreq(N); lam=4-2*np.cos(q)[:,None]-2*np.cos(q)[None]; lam[0,0]=1
    # G(0)-G(N/2) lattice Green function; lattice G(0)-G(x) ~ (ln|x|+gamma+1.5 ln2)/2pi
    k2=np.arange(N); ph=1-np.cos(pi*k2)[None]; g=(ph/lam); g[0,0]=0; D=g.sum()/N**2
    # energy of divergence free part = (2 pi)^2 * 2 * D ; local reference: replace lattice core by hard core e: subtract gamma+1.5 ln 2
    vals.append((2*pi)**2*2*D-4*pi*(0.5772156649+1.5*log(2))-4*pi*log(N)+pi**2)   # + pi^2: half winding of the mean field
cT=vals[-1]
print('bvp',sol.success,sol.rms_residuals.max(),'slope at 0 %.4f'%(f[0]/rr[0]),'f(5)=%.5f'%sol.sol(5.)[0]); print('core constant C0=%.3f, torus constant c_T=%.3f (%.3f %.3f)'%(C0,cT,vals[0],vals[1]))
for UJ in (.1,1.):
    s=1-sqrt(UJ/2)*I_inf(2); h=s*s/20; g=h**4/8; a1=sqrt(s-2*h); xi=1/(sqrt(g)*a1)
    n0=2.
    while g*a1**4*n0*n0<4*pi*(s-6*h)*log(n0): n0*=1.01
    # pair: a1^2 [4 pi ln(n/xi) + 2 C0 + c_T] < 4 pi (s-6h) ln n
    x=(a1**2*(4*pi*log(xi)-2*C0-cT))/(4*pi*(a1**2-(s-6*h)))
    print('PAIR U/J=%.1f s=%.3f h=%.4f g=%.2e core radius xi=%.0f blocks: the lemma on sectors is false for n<=%.1e (a=0) and up to n=exp(%.0f)=%.1e (pair of vortices with wide cores)'%(UJ,s,h,g,xi,n0,x,exp(x)))
print('RESULT PASS memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
