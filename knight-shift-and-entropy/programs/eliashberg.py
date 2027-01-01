# Eliashberg equations, Einstein phonon of energy 1, one band, mu* at a fixed cutoff energy CUT. Spin response with the odd-frequency pair part.
import numpy as np, resource
from numpy import pi
from scipy.special import digamma
def grid(T,cut):
    M=int(round(cut/(2*pi*T))); n=np.arange(-M,M); return M,n,pi*T*(2*n+1)
def solve(T,lam,mu,M):
    n=np.arange(-M,M); wn=pi*T*(2*n+1); D=n[:,None]-n[None,:]; L=lam/(1+(2*pi*T*D)**2)
    l=lam/(1+(2*pi*T*np.arange(0,2*M+1))**2); cs=np.concatenate([[0.],np.cumsum(l)]); q=np.arange(M); tail=pi*T*(cs[M+q+1]-cs[M-q])  # sum over |n|>M, telescoped, exact
    Wn=wn+pi*T*(L@np.sign(wn)); N=2*M
    # Newton on positive frequencies, unknown a=A, p=Phi
    Lp=L[M:,M:]; Lm=L[M:,:M][:,::-1]; O=pi*T*(Lp-Lm); E=pi*T*(Lp+Lm-2*mu); w0=wn[M:]; w=w0+tail; W0=Wn[M:]+tail; A=W0.copy(); P=.2*lam/(1+w*w)
    for it in range(400):
        R=np.hypot(A,P); A=w+O@(A/R); P=E@(P/R)
    for it in range(12):
        R=np.hypot(A,P); F=np.concatenate([A-w-O@(A/R),P-E@(P/R)]); aa=P*P/R**3; ap=-A*P/R**3; pp=A*A/R**3
        J=np.block([[np.eye(M)-O*aa,-O*ap],[-E*ap,np.eye(M)-E*pp]]); d=np.linalg.solve(J,-F); A=A+d[:M]; P=P+d[M:]
        if abs(d).max()<1e-14: break
    R=np.hypot(A,P); dF=-2*pi*T*((R-W0)+w*(A/R-1)).sum()
    aa=P*P/R**3; ap=-A*P/R**3; pp=A*A/R**3; Ee=pi*T*(Lp+Lm); Oo=pi*T*(Lp-Lm)
    J=np.block([[np.eye(M)-Ee*aa,-Ee*ap],[-Oo*ap,np.eye(M)-Oo*pp]]); x=np.linalg.solve(J,np.concatenate([np.ones(M),np.zeros(M)])); eta,zeta=x[:M],x[M:]
    K=1-2*pi*T*(aa*eta+ap*zeta).sum(); return dF,K,(P*w0/A)[0],it
def point(T,lam,mu,cut=20.):
    M,_,_=grid(T,cut); wc=2*pi*T*M; m=lambda t: 0. if mu==0 else 1/(1/mu-np.log(2*pi*t*M/cut)); h=T*2e-3
    a=solve(T+h,lam,m(T+h),M); b=solve(T-h,lam,m(T-h),M); c=solve(T,lam,m(T),M); dS=-(a[0]-b[0])/(2*h)
    return c[1],dS,c[2],c[3]
def Fn(T,lam): return -(pi**2/3)*T*T - lam*(np.log(2*pi*T)+digamma(1+1j/(2*pi*T)).real)
def Sn(T,lam): h=T*1e-3; return -(Fn(T+h,lam)-Fn(T-h,lam))/(2*h)
def tc(lam,mu,cut=20.):
    def ev(T):
        M,n,wn=grid(T,cut); mm=0. if mu==0 else 1/(1/mu-np.log(2*pi*T*M/cut)); w=wn[M:]; D=n[:,None]-n[None,:]; L=lam/(1+(2*pi*T*D)**2); Lp=L[M:,M:]; Lm=L[M:,:M][:,::-1]
        Z=w+pi*T*((Lp-Lm)@np.ones(M)); B=pi*T*(Lp+Lm-2*mm)/np.sqrt(Z[:,None]*Z[None,:]); return np.linalg.eigvalsh(B)[-1]
    a,b=.004,.6
    for _ in range(30):
        m=np.sqrt(a*b); a,b=(m,b) if ev(m)>1 else (a,m)
    return m
if __name__=='__main__':
    print("# S = S_s/S_n with the normal entropy of the same model at the same T; R = 1/(1+lam); columns: cut lam mu Tc t K S W_R(S) W_R(Y(S))")
    from window import Yinv
    for cut,sets,ts in ((20.,((.5,0.),(.7,.1),(1.,.1),(1.5,0.),(1.5,.2),(2.,.2),(3.,.1)),(.45,.55,.65,.78,.97)),(40.,((1.5,0.),(2.,.2)),(.55,.78))):
        for lam,mu in sets:
            Tc=tc(lam,mu,cut); R=1/(1+lam); W=lambda x:x/(R+(1-R)*x)
            for t in ts:
                K,dS,_,_=point(t*Tc,lam,mu,cut); S=1+dS/Sn(t*Tc,lam); print("E %g %g %g %.4f %g %.4f %.4f %.4f %.4f"%(cut,lam,mu,Tc,t,K,S,W(S),W(Yinv(S))))
            assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<2.8e8 or resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<2.8e5*1024
