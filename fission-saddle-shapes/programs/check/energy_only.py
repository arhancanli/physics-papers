# Floating point, not part of the proof: only the energy is used, no potentials, no curvature: r(theta)=sum a_l P_l, l even; E=Per+kap*D with
# D=(1/2)(-1/6) oint oint (R.dS)(R.dS')/|R| (two divergence theorems), phi integral by AGM; saddle by Newton with finite differences of E alone.
import numpy as np,sys
from numpy.polynomial import legendre as Lg
def agm(a,b):
    s=0*a; c2=None; f=0.5
    a0=a.copy(); b=b.copy(); a=a.copy(); S=np.zeros_like(a)
    for n in range(1,9):
        c=(a-b)/2; a,b=(a+b)/2,np.sqrt(a*b); f*=2; S=S+f*c*c   # sum_{n>=1} 2^(n-1) c_n^2 (in units of a0^2)
    return a,S/(a0*a0)
class En:
    def __init__(s,N,lmax):
        x,w=Lg.leggauss(N); s.t=x; s.w=w; s.ls=list(range(0,lmax+1,2)); V=Lg.legvander(x,lmax); s.P=V[:,s.ls]; s.dP=np.array([Lg.legval(x,Lg.legder(np.eye(lmax+1)[l])) if l else 0*x for l in s.ls]).T; s.s=np.sqrt(1-x*x)
    def __call__(s,a,x):   # a: coefficients l>=2 (a_0 from the volume)
        q=np.concatenate([[1.],a]); r=s.P@q; vol=2*np.pi/3*(s.w@r**3); f=(4*np.pi/3/vol)**(1/3); r=r*f; rp=-s.s*(s.dP@q)*f   # d/dtheta
        per=2*np.pi*(s.w@(r*np.sqrt(r*r+rp*rp))); R=r*s.s; Z=r*s.t; Rt=rp*s.s+r*s.t; Zt=rp*s.t-r*s.s
        # n dS = (-Zt, Rt) R dtheta dphi (cylindrical), dtheta = w/s
        nr=-Zt*R/s.s*s.w; nz=Rt*R/s.s*s.w
        R1,R2=R[:,None],R[None,:]; dz=Z[:,None]-Z[None,:]; C=R1**2+R2**2+dz**2; P=2*R1*R2; A=np.sqrt(C+P); B=np.sqrt(np.maximum((R1-R2)**2+dz**2,1e-300)); g,s1=agm(A/A,B/A)
        K=np.pi/(2*g); I0=4*K/A; I1=4*K*A/P*s1; I2=(4*(C/P)*I1-I0)/3   # int cos(m phi)/|R|
        # X.n1=(R1-R2 cos)nr1+dz nz1 ; X.n2=(R1 cos-R2)nr2+dz nz2 with X=x1-x2
        a1=R1*nr[:,None]+dz*nz[:,None]; b1=-R2*nr[:,None]; a2=-R2*nr[None,:]+dz*nz[None,:]; b2=R1*nr[None,:]
        J=a1*a2*I0+(a1*b2+a2*b1)*I1+b1*b2*(I0+I2)/2; np.fill_diagonal(J,-16/3*R*nr*nr); D=0.5*(-1/6)*2*np.pi*J.sum()*(-1)*(-1)
        return per,D,r
def B(e,a,x,ball):
    p,D,_=e(a,x); k=15*x/(2*np.pi); return ((p-ball[0])+k*(D-ball[1]))/(4*np.pi)
def grad_hess(f,a,h):
    n=len(a); f0=f(a); g=np.zeros(n); H=np.zeros((n,n)); fp=np.zeros(n); fm=np.zeros(n); E=np.eye(n)*h
    for i in range(n): fp[i]=f(a+E[i]); fm[i]=f(a-E[i]); g[i]=(fp[i]-fm[i])/2/h[i]; H[i,i]=(fp[i]-2*f0+fm[i])/h[i]**2
    for i in range(n):
        for j in range(i): H[i,j]=H[j,i]=(f(a+E[i]+E[j])-f(a+E[i])-f(a+E[j])+2*f0-f(a-E[i])-f(a-E[j])+f(a-E[i]-E[j]))/2/h[i]/h[j]
    return f0,g,H
if __name__=='__main__':
    N=int(sys.argv[1]); lm=int(sys.argv[2]); xs=[float(v) for v in sys.argv[3].split(',')]; e=En(N,lm); n=lm//2; z=np.zeros(n); ball=e(z,0.); print('ball: Per/4pi-1 %.1e  D/(16pi^2/15)-1 %.1e'%(ball[0]/4/np.pi-1,ball[1]/(16*np.pi**2/15)-1))
    a=z.copy(); a[0]=7/3*0.03; ls=np.arange(2,lm+1,2); h=2e-3/ls
    path=sorted(set(np.round(np.arange(.97,min(xs)-1e-9,-.01),6))|set(xs),reverse=True); prev=None
    for x in path:
        a0=a.copy()
        if prev is not None: a=a+(a-prev[1])/(prev[2]-prev[0])*(x-prev[2]) if prev[0] else a*(1-x)/(1-prev[2])
        f=lambda q: B(e,q,x,ball)
        for it in range(8):
            f0,g,H=grad_hess(f,a,h); d=np.linalg.solve(H,-g); a=a+d
            if abs(d).max()<1e-8: break
        prev=(prev[2] if prev else None,a0,x)
        if x in xs:
            fv=f(a); r=e(a,x)[2]; w=np.linalg.eigvalsh(H*np.outer(1/ls,1/ls)); req=Lg.legval(0.,np.insert(np.zeros(2*n),0,0)) if 0 else None; q=np.concatenate([[1.],a]); fac=r[0]/(e.P[0]@q); half=lambda t: fac*sum(c*Lg.legval(t,np.eye(lm+1)[l]) for c,l in zip(q,e.ls))
            t=np.linspace(0,1,2001); rho=np.array(half(t))*np.sqrt(1-t*t); print('x=%.4f B=%.9f its %d  negative eigenvalues of the even Hessian: %d (lowest %.3f, next %.3f)  half length %.6f equator radius %.6f max radius %.6f a_max %.1e'%(x,fv,it+1,(w<0).sum(),w[0]*1,w[1],half(1.),half(0.),rho.max(),abs(a[-1])))
