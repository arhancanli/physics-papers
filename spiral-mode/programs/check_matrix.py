"""Floating-point control: finite sum (Gauss nodes in a) by an own route (Runge-Kutta orbits, trapezoidal rule in t) against the stored small matrices of program 1 and program 2.
python check_matrix.py SMALL1.npz SMALL2.npz L     (A=12, h=1/8, 40 nodes, theta=0.32, harmonics |l|<=L; L=320 is needed)"""
import numpy as np, sys
from scipy.integrate import solve_ivp, quad
from scipy.optimize import brentq
from scipy.special import loggamma
A,q,na,TH=12,8,40,.32; h=1/q; n=A*q; al=np.arange(-n,n+1)*h; sK=np.sqrt(.5*np.exp(2*(loggamma(1.25+.5j*al).real-loggamma(1.75+.5j*al).real)))
x,w=np.polynomial.legendre.leggauss(na); C0=1/(np.sqrt(2*np.pi/7)*quad(lambda v:v**6*np.exp(3.5-3.5*v*v),0,8,epsabs=1e-14)[0]); f=lambda s,y:[y[1],y[0]**-3-1/y[0],y[0]**-2]; ls=np.arange(-int(sys.argv[3]),int(sys.argv[3])+1)
t=np.arange(-11,45,.02); X=np.exp(t+1j*TH); H=X**4/(1+X**4); xHp=4*X**4/(1+X**4)**2; eta=np.arange(-2*n,2*n+1)*h; Et=np.exp(1j*np.outer(t,eta))*.02; i=np.arange(2*n+1); idx=i[None]-i[:,None]+2*n; M=np.zeros((2*n+1,)*2,complex); M1=M.copy(); om=.878886+.127205j
for a,wt in zip(1.05*(x+1),1.05*w):
    s2=np.sinh(2*a); c=.5*np.log(s2/(2*a)); U2=2*c+2*a/np.tanh(2*a)-1; dU=4/np.tanh(2*a)-1/a-4*a/s2**2; rp=np.exp(c-a)
    def ev(s,y): return y[1]
    ev.direction=-1; ev.terminal=True
    Th=solve_ivp(f,(0,300),[rp,0,0],method='DOP853',rtol=1e-13,atol=1e-15,events=ev,first_step=1e-4).t_events[0][-1]; NS=6000; s=np.linspace(0,Th,NS+1); y=solve_ivp(f,(0,Th),[rp,0,0],method='DOP853',rtol=1e-13,atol=1e-15,t_eval=s,max_step=Th/200).y
    kap=np.pi/Th; Om=y[2][-1]/Th; ww=np.ones(NS+1); ww[0]=ww[-1]=.5; ww/=NS; Q=np.cos(2*(y[2]-Om*s)[None]-np.outer(ls,kap*s))@(ww[:,None]*np.exp(np.outer(np.log(y[0]),-.5+1j*al))); nu=ls*kap+2*Om; mu=np.exp(-3.5*U2)*dU/2/kap*wt
    R=((7*nu-12)[:,None]*H-2*xHp)/(nu[:,None]-om*X); F=R@Et; G=(R*X/(nu[:,None]-om*X))@Et
    for l in range(len(ls)): P=mu*np.outer(Q[l].conj(),Q[l]); M+=P*F[l][idx]; M1+=P*G[l][idx]
M=C0*h*M*sK[:,None]*sK; M1=C0*h*M1*sK[:,None]*sK; nr=lambda X:np.linalg.norm(X,2); a,b=np.load(sys.argv[1]),np.load(sys.argv[2])
print('RESULT norms of differences: own-program1 %.1e, own-program2 %.1e, program1-program2 %.1e ; derivative %.1e %.1e %.1e ; norm of M %.3f'%(nr(M-a['M']),nr(M-b['M']),nr(a['M']-b['M']),nr(M1-a['M1']),nr(M1-b['M1']),nr(a['M1']-b['M1']),nr(M)))
