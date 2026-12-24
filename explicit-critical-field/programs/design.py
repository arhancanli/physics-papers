# test functions (floating point search) for the certificate, and the lists of exponents KS, BK; used by the Python programs. Grid = torus sum N points per direction.
import numpy as np
def bfgs(f,x,lo,hi,it=120):
    # projected BFGS with forward differences
    n=len(x);x=np.clip(x,lo,hi);H=np.eye(n)*.05;fx=f(x)
    def grad(x,fx):
        g=np.empty(n)
        for i in range(n):
            h=1e-6 if x[i]+1e-6<=hi[i] else -1e-6;y=x.copy();y[i]+=h;g[i]=(f(y)-fx)/h
        return g
    g=grad(x,fx)
    for k in range(it):
        act=((x<=lo)&(g>0))|((x>=hi)&(g<0));d=-(H@np.where(act,0,g));d[act]=0
        if d@g>=0: H=np.eye(n)*.05;d=-np.where(act,0,g)*.05
        t=1.
        while t>1e-6:
            y=np.clip(x+t*d,lo,hi);fy=f(y)
            if fy<fx+1e-4*(g@(y-x)): break
            t*=.4
        else: break
        gy=grad(y,fy);s=y-x;v=gy-g;sv=s@v
        if fx-fy<1e-8 and k>25: x,fx=y,fy;break
        if sv>1e-14:
            I=np.eye(n);r=1/sv;H=(I-r*np.outer(s,v))@H@(I-r*np.outer(v,s))+r*np.outer(s,s)
        x,fx,g=y,fy,gy
    return x,fx
def grid(N):
    k=np.arange(N//2+1);p=2*np.pi*k/N;m=np.where((k==0)|(2*k==N),1.,2.)/N
    I,J,K=np.meshgrid(k,k,k,indexing='ij');s=(I>=J)&(J>=K)
    mult=np.where((I==J)&(J==K),1,np.where((I==J)|(J==K),3,6))[s]
    I,J,K=I[s],J[s],K[s]
    return np.array([p[I],p[J],p[K]]),mult*m[I]*m[J]*m[K]
KS=[0,1,2,3,5,8,13,21,34,55,90,145,235]
BK=[(k,t) for t in (0,.7,2,6) for k in (0,1,2,4,7,12,20,35,60,100,180,330)]+[(k,t) for t in (0,2) for k in (600,1100,1900,2900)]+[(4300,0)]+[(k,t) for t in (15,35,80) for k in (0,1,2)]
def graded(N,pw=2.0):
    # Gauss-Legendre in x, p = pi x^pw on [0,pi]
    x,g=np.polynomial.legendre.leggauss(N);x=(x+1)/2;g=g/2
    p=np.pi*x**pw;wt=pw*x**(pw-1)*g
    I,J,K=np.meshgrid(*[np.arange(N)]*3,indexing='ij');m=(I>=J)&(J>=K)
    mult=np.where((I==J)&(J==K),1,np.where((I==J)|(J==K),3,6))[m];I,J,K=I[m],J[m],K[m]
    return np.array([p[I],p[J],p[K]]),mult*wt[I]*wt[J]*wt[K]
class Grid:
    def __init__(s,N,gr=False):
        P,s.W=graded(N) if gr else grid(N);c=np.cos(P);s.C=c.mean(0);s.q=(1+s.C)/2;s.w=(np.sin(P)**2).sum(0);s.om=1-s.C;s.E=12*(1-s.q)
        with np.errstate(under='ignore'):
            s.QK=np.array([s.q**k for k in KS]);s.QB=np.array([s.q**k*np.exp(-t*s.w) for k,t in BK])
        s.ok=s.w>1e-12
def etr(mu): return (6+mu)**2/24
class Des:
    def __init__(s,g,rho,G,mu,m0=.3,n1=2000,etamax=.92,kap=9e-4,tau=80.,zb=None,sl=1.0):
        s.g=g;s.rho,s.G,s.mu,s.m0,s.n1,s.tau,s.kap=rho,G,mu,m0,n1,tau,kap
        s.z=1-2*rho;s.a0=12*G-mu*s.z
        s.zeta=max(1-4*rho,4*G-4/3)
        s.Mb=s.a0-6*s.zeta*g.C+m0
        M2=2*s.a0+m0
        s.Ei=((M2-s.Mb)/np.sqrt(m0)+(s.Mb-m0)/np.sqrt(M2))/(M2-m0)
        s.c2=g.q**(2*n1);s.r=np.exp(-tau*g.w)
        t=np.linspace(0,np.pi,20001);R1=np.trapezoid(np.exp(-tau*np.sin(t)**2),t)/np.pi
        s.R0=R1**3;s.RX=.5*np.sqrt(6*s.a0/kap)*s.R0;s.etamax=etamax
    def cE(s,eta): return max(eta-2/3+.014,0)/4*1.15
    def T(s,al,eta,L):
        g=s.g;h1=al@g.QK;D=eta*(1-s.c2)-g.om-s.cE(eta)*g.E*s.r
        with np.errstate(divide='ignore',invalid='ignore'): t=np.where(g.ok,(D/(L*g.w)+h1**4/4)/(2*h1),0)
        return h1,t
    def val(s,h1,Ps,eta,L):
        g=s.g
        I=(g.W*g.w*(Ps**2*np.sqrt(s.Mb)-s.z*Ps*h1+s.z**2*h1**2*s.Ei/4+s.z*h1**4/4)).sum()
        return eta*s.rho-(s.rho-s.G)-L*(.75*s.G+I)-s.cE(eta)*s.RX
    def design(s,eta0,L0,it=250):
        def f(x):
            al=np.exp(x[2:]);eta=min(np.exp(x[0]),s.etamax);L=np.exp(x[1])
            h1,T=s.T(al,eta,L);return -s.val(h1,np.maximum(T,0),eta,L)/eta
        x0=np.r_[np.log(eta0),np.log(L0),np.log(np.array([.05]+[.3]*3+[.3]*9))]
        n=len(KS);X,F=bfgs(f,x0,np.r_[-3,-5,[-9.]*n],np.r_[np.log(s.etamax),0,[2.]*n],it)
        s.eta=float(np.exp(X[0]));s.L=float(np.exp(X[1]));s.al=np.exp(X[2:]);s.s_id=-F
        return s
    def points(s):
        g=s.g;u=np.repeat(np.geomspace(3e-6,.12,240),3);lo=1-(1-6*u)**2;hi=12*u*(1-u);w2=lo+(hi-lo)*np.tile([0,.5,1.],240);q2=1-u
        with np.errstate(under='ignore'):
            Q2=np.array([q2**k*np.exp(-t*w2) for k,t in BK]);h2=s.al@np.array([q2**k for k in KS])
        ok=g.ok&(g.om>.05);s.h1=s.al@g.QK
        s.pq=np.r_[g.q[ok],q2];s.pw=np.r_[g.w[ok],w2];s.ph=np.r_[s.h1[ok],h2];s.pB=np.hstack([g.QB[:,ok],Q2]);s.nr=len(u)
        D=s.eta*(1-1.10*s.pq**(2*s.n1))-2*(1-s.pq)-s.cE(s.eta)*12*(1-s.pq)*np.exp(-s.tau*s.pw)
        s.pT=(D/(s.L*s.pw)+s.ph**4/4)/(2*s.ph)
        s.add=np.zeros(len(s.pq))
    def fit(s,ridge=1e-7,pen=1e5,its=100):
        g=s.g;T=s.pT+s.add/(2*s.ph*s.pw);QB=s.pB;n=QB.shape[0];wq=g.W*g.w
        H=2*(g.QB*(wq*np.sqrt(s.Mb)))@g.QB.T+ridge*np.eye(n);b=(wq*s.z*s.h1)@g.QB.T
        sc=1/np.maximum(np.abs(T),.3)**2/len(T);sc[-s.nr:]*=len(T)/s.nr/6
        be=np.linalg.solve(H+pen*(QB*sc)@QB.T,b+pen*(QB*sc)@T)
        for it in range(its):
            act=QB.T@be<T
            b2=np.linalg.solve(H+pen*(QB[:,act]*sc[act])@QB[:,act].T,b+pen*(QB[:,act]*sc[act])@T[act])
            if np.abs(b2-be).max()<1e-8*np.abs(be).max(): break
            be=.5*be+.5*b2
        s.be=be;s.Ps=be@g.QB;s.s_fit=s.val(s.h1,s.Ps,s.eta,s.L)/s.eta
        return s
