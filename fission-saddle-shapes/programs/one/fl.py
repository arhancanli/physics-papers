# Floating point: critical shapes of Per + kappa*D, D=(1/2) double integral 1/|x-y|, volume 4pi/3, kappa=15x/(2pi).
# Conformal parameter t in [-1,1] of the surface of revolution (rho = b(t) sqrt(1-t^2), z(t)); Dirichlet form = that of the unit sphere.
import numpy as np
from numpy.polynomial import legendre as L
pi=np.pi
CF=1.0
class Grid:
    def __init__(s,N,K):
        s.N=N; s.K=K; s.t,s.w=L.leggauss(N); s.R=np.sqrt(1-s.t**2)
        s.V=L.legvander(s.t,K); s.P=(s.V*s.w[:,None]).T*(np.arange(K+1)+.5)[:,None]
    def co(s,f): return s.P@f
    def ev(s,c,t=None): return L.legval(s.t if t is None else t,c)
def yb(m,lmax,t):   # orthonormal associated Legendre / R^m , l=m..lmax, as polynomials (multiply by R^m)
    R=np.sqrt(1-t*t); out=[]
    from math import lgamma,exp
    c=np.sqrt((2*m+1)/2.*np.exp(lgamma(2*m+1)-2*lgamma(m+1)-2*m*np.log(2))); p0=np.full_like(t,c); out.append(p0); p1=np.sqrt(2*m+3)*t*p0
    out.append(p1)
    for l in range(m+2,lmax+1):
        a=np.sqrt((4*l*l-1)/(l*l-m*m)); bb=np.sqrt(((l-1)**2-m*m)/(4*(l-1)**2-1.)); out.append(a*(t*out[-1]-bb*out[-2]))
    return np.array(out[:lmax-m+1]).T
def pq(m,M,x,kind):   # d^m/dx^m of P_n (kind P) or Q_n (kind Q), n=0..M
    x=np.asarray(x); A=np.zeros((M+1,)+x.shape)
    if kind=='P':
        v=1.
        for k in range(1,m+1): v*=(2*k-1)
        A[m]=v
        for n in range(m,M): A[n+1]=((2*n+1)*x*A[n]-(n+m)*(A[n-1] if n>m else 0))/(n-m+1)
        return A
    MM=M+60+int(40/np.sqrt(np.min(x)-1+1e-3)) if np.min(x)<2 else M+60
    MM=min(MM,4000)
    q=np.zeros((M+2,)+x.shape); a=np.zeros_like(x); b=np.ones_like(x)*1e-280
    r=np.zeros((MM+1,)+x.shape); rr=np.zeros_like(x)
    for n in range(MM,0,-1):  # ratio q_n/q_{n-1}
        rr=n/((2*n+1)*x-(n+1)*rr); 
        if n<=M+1: r[n]=rr
    q[0]=.5*np.log((x+1)/(x-1))
    for n in range(1,M+2): q[n]=q[n-1]*r[n]
    for k in range(m):
        p=np.zeros_like(q); p[0]= (-1/(x*x-1) if k==0 else -2*k*x*q[0]/(x*x-1)) if k==0 else 0
        if k>0: p[0]=dq0(k+1,x)
        for n in range(1,M+2): p[n]=((n-k)*x*q[n]-(n+k)*q[n-1])/(x*x-1)
        q=p
    return q[:M+1]
def dq0(k,x):  # k-th derivative of .5 log((x+1)/(x-1))
    from math import factorial
    return .5*(-1)**(k-1)*factorial(k-1)*((x+1)**-k-(x-1.)**-k)
class Shape:
    def __init__(s,G,b,z,c=None,M=40):
        s.G=G; t,R=G.t,G.R; s.bc=G.co(b); s.zc=G.co(z); s.b=G.ev(s.bc); s.z=G.ev(s.zc); s.db=L.legval(t,L.legder(s.bc)); s.dz=L.legval(t,L.legder(s.zc))
        s.g=np.sqrt((s.db*R**2-t*s.b)**2+R**2*s.dz**2); s.nr=s.dz/s.g; s.nz=(t*s.b-R**2*s.db)/s.g   # nu_rho = R*nr
        s.k2=s.dz/(s.g*s.b); s.k1=L.legval(t,L.legder(G.co(s.nz)))/s.dz; s.H=s.k1+s.k2; s.rho=s.b*R
        s.da=G.w*s.b*s.g*2*pi     # area weights
        s.xn=s.rho*R*s.nr+s.z*s.nz
        s.area=s.da.sum(); s.vol=(s.da*s.xn).sum()/3
        za=L.legval(1.,s.zc); rm=s.rho.max(); s.c=c or CF*max(za-rm,.15)
        s.M=M; s.F={}
    def basis(s,m):
        c=s.c; z=s.z; rho=s.rho; Rp=np.sqrt(rho**2+(z+c)**2); Rm=np.sqrt(rho**2+(z-c)**2); xi=(Rp+Rm)/2/c; et=(Rp-Rm)/2/c
        nr=s.nr*s.G.R; dp=(rho*nr+(z+c)*s.nz)/Rp; dm=(rho*nr+(z-c)*s.nz)/Rm; dxi=(dp+dm)/2/c; det=(dp-dm)/2/c
        M=s.M; Pe=pq(m,M,et,'P'); Pe1=pq(m+1,M,et,'P'); Pi=pq(m,M,xi,'P'); Pi1=pq(m+1,M,xi,'P'); Q=pq(m,M,xi,'Q'); Q1=pq(m+1,M,xi,'Q')
        bm=s.b**m; extra=m*s.b**(m-1)*s.nr if m else 0*bm
        def f(A,A1): return (bm*A*Pe)[m:].T,(extra*A*Pe+bm*(A1*Pe*dxi+A*Pe1*det))[m:].T
        I,dI=f(Pi,Pi1); E,dE=f(Q,Q1); a=1/np.abs(I).max(0); e=1/np.abs(E).max(0)
        return I*a,dI*a,E*e,dE*e
    def solver(s,m):
        if m not in s.F:
            I,dI,E,dE=s.basis(m); w=np.sqrt(s.G.w*s.G.R**(2*m)); sc=.1
            A=np.block([[I,-E],[dI*sc,-dE*sc]])*np.concatenate([w,w])[:,None]
            s.F[m]=(np.linalg.pinv(A,rcond=1e-14),A,I,E,w,sc)
        return s.F[m]
    def S(s,m,f,err=False):     # single layer potential of f(t) R^m cos(m phi), divided by R^m; f = array (N,k)
        pin,A,I,E,w,sc=s.solver(m); f=np.asarray(f); one=f.ndim==1; f=f.reshape(len(s.b),-1)
        rhs=np.concatenate([0*f,4*pi*f*sc])*np.concatenate([w,w])[:,None]; u=pin@rhs; n=I.shape[1]; r=I@u[:n]
        if err: print('fit residual m',m,np.abs((A@u-rhs)/np.concatenate([w,w])[:,None]).max())
        return r[:,0] if one else r
    def pot(s,err=False):
        R=s.G.R; s.Sz=s.S(0,s.nz,err); s.Sr=s.S(1,s.nr,err); Sx=s.S(0,s.xn,err)   # Sr*R = radial part
        s.v=.5*(Sx-(s.rho*R*s.Sr+s.z*s.Sz)); s.dv=-(R**2*s.nr*s.Sr+s.nz*s.Sz)
        x2=s.rho**2+s.z**2; s.D=.5*(-4*pi/6*(s.da*x2*s.xn).sum()/5+(s.da*(s.v*s.xn/3-x2*s.dv/6)).sum())
    def form(s,m,kap,lmax):   # matrix of Q_m in orthonormal associated Legendre functions; also mass matrix with b*g
        G=s.G; Y=yb(m,lmax,G.t); ww=G.w*G.R**(2*m); l=np.arange(m,lmax+1); mu=s.b*s.g
        # Dirichlet form: rho/speed = b R^2/g ; m^2 speed/rho = m^2 g/(b R^2). conformal: b=g
        W=mu*(s.k1**2+s.k2**2-kap*s.dv); SS=s.S(m,Y); h=s.b/s.g; q=s.g/s.b; R2=G.R**2
        dY=np.array([L.legval(G.t,L.legder(G.co(Y[:,j]))) for j in range(Y.shape[1])]).T*R2[:,None]-m*G.t[:,None]*Y   # R*d/dt(R^m Y)/R^(m-1)... = (1-t^2)f'/R^m
        wr=G.w*G.R**(2*m-2)
        A=(dY.T*(wr*h))@dY+(m*m*(Y.T*(wr*q))@Y if m else 0)-(Y.T*(ww*W))@Y+kap*(Y.T*(ww*mu))@SS
        return A,(Y.T*(ww*mu))@Y,Y,W
def conformal(G,s,phi):     # displaced curve gamma+phi*nu, new conformal parameter, volume 4pi/3
    t=G.t; b=s.b+phi*s.nr; z=s.z+phi*s.nz
    for it in range(3):
        bc=G.co(b); zc=G.co(z); db=L.legval(t,L.legder(bc)); dz=L.legval(t,L.legder(zc)); R2=1-t*t
        g=np.sqrt((db*R2-t*b)**2+R2*dz**2); q=(g/b-1)/R2; qc=G.co(q); Qc=L.legint(qc,lbnd=0)
        tn=t.copy()
        for k in range(60):
            f=np.arctanh(tn)+L.legval(tn,Qc)-np.arctanh(t); d=1/(1-tn**2)+L.legval(tn,qc); st=f/d; tn=np.clip(tn-st,-1+(1+tn)*.1,1-(1-tn)*.1)
            if np.abs(st).max()<1e-15: break
        Rn=np.sqrt(1-tn**2); b=L.legval(tn,bc)*Rn/G.R; z=L.legval(tn,zc)
        b=(b+b[::-1])/2; z=(z-z[::-1])/2
    u=Shape(G,b,z,M=s.M); f=(4*pi/3/u.vol)**(1/3); return Shape(G,b*f,z*f,M=s.M)
def newton(s,x,its=12,tol=1e-11,verb=0,lmax=None):
    kap=15*x/2/pi; G=s.G; lmax=lmax or G.K-6
    for i in range(its):
        s.pot(); mu=s.b*s.g; f=s.H+kap*s.v; lam=(s.da*f).sum()/s.da.sum(); r=f-lam; e=np.abs(r).max()
        if verb: print('  it',i,'res',e)
        if e<tol or i==its-1: break
        A,MM,Y,W=s.form(0,kap,lmax); k=np.arange(0,lmax+1,2); A=A[np.ix_(k,k)]; Y=Y[:,k]; q=Y.T@(G.w*mu); n=len(k)
        B=np.block([[A,-q[:,None]],[q[None,:],np.zeros((1,1))]]); u=np.linalg.solve(B,np.concatenate([-Y.T@(G.w*mu*r),[0]]))
        phi=Y@u[:n]; a=min(1,.25/np.abs(phi).max()); s=conformal(G,s,a*phi)
    s.lam=lam; s.res=e; s.x=x; s.kap=kap; return s
def start(G,a2,M=40):
    t=G.t; r=1+a2*(1.5*t*t-.5); s=Shape(G,np.ones_like(t),t.copy(),M=M); s2=Shape(G,r,r*t,M=M); s2.nr=0*t; s2.nz=0*t; return conformal(G,s2,0*t)
def report(s):
    B=(s.area+s.kap*s.D-4*pi*(1+2*s.x))/4/pi; return B
def eigs(s,m,lmax=30):
    A,MM,Y,W=s.form(m,s.kap,lmax); import scipy.linalg as sl
    e=sl.eigh((A+A.T)/2,MM,eigvals_only=True); return e,np.abs(A-A.T).max(),W
