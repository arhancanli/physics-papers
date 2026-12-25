# separate program (library): loss of a uniform charge in a cubic crystal of polarisable balls. a=c=q=1, Gaussian.
# Method: retarded Ewald sum of POINT dipoles times exact ball factor s(w)^2, dynamic self field by the pair-distance law,
# 2-dimensional Ewald sum for the field of the charge (line source K0), limit of vanishing absorption by a complex contour in |K_perp| (no roots, no residues).
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard as _g
def guard(): _g.check(95)
def limit(mb=97): pass
rss=_g.rss
import numpy as np
from math import pi,sqrt,factorial
from scipy.special import erfc,erfi,expn,k0,k1
from numpy.polynomial.legendre import leggauss
E=sqrt(pi); I3=np.eye(3)
r=np.arange(-6,7); LR=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1).T.astype(float)
n2=(LR**2).sum(1); GV=2*pi*LR[n2<=20]; RV=LR[(n2>0)&(n2<=30)]
g2=np.array(np.meshgrid(r,r,indexing='ij')).reshape(2,-1).T.astype(float); G2=2*pi*g2[(g2**2).sum(1)<=30]; M2=g2
def s(x): return 1-x*x/10+x**4/280-x**6/15120 if x<.3 else 3*(np.sin(x)-x*np.cos(x))/x**3
def selfdyn(w,r0):                    # (2/3) w^2 <cos(w r)/r>, pair distances of a ball: 3u^2-9u^3/4+3u^5/16
    x,g=leggauss(30); u=x+1; P=3*u-9*u*u/4+3*u**4/16
    return (2/3)*w*w*(g*P*np.cos(w*r0*u)).sum()/r0
def Mmat(K,w,r0):                     # K: (N,3) complex
    y=w/(2*E); Q=K[:,None,:]+GV[None]; q2=(Q*Q).sum(-1)
    c=4*pi*np.exp(-(q2-w*w)/(4*E*E))/(q2-w*w)
    S=w*w*c.sum(1)[:,None,None]*I3-np.einsum('ng,nga,ngb->nab',c,Q,Q,optimize=True)
    R=np.sqrt((RV**2).sum(1)); z=np.exp(1j*w*R)*erfc(E*R+1j*y); ga=np.exp(-E*E*R*R+y*y)
    h=z.real/R; h1=((1j*w*z).real-2*E/sqrt(pi)*ga)/R-h/R; src=4*pi*(E/sqrt(pi))**3*ga; h2=src-2*h1/R-w*w*h
    n=RV/R[:,None]; ph=np.exp(1j*(K@RV.T))
    A=(w*w*h+h1/R)[:,None,None]*I3+((h2-h1/R)[:,None,None])*(n[:,:,None]*n[:,None,:])
    S=S+np.einsum('nr,rab->nab',ph,A)
    S=S+I3*((2/3)*w*w*(w*erfi(y)-2*E/sqrt(pi)*np.exp(y*y))+4*E**3/(3*sqrt(pi))*np.exp(y*y))
    return s(w*r0)**2*S+selfdyn(w,r0)*I3
def Fline(d,w,v):                     # field at displacement d (2-vector) from the line, factor e^{iwz/v} taken out
    ka=w*sqrt(1/v**2-1); rr=np.hypot(d[...,0],d[...,1])
    return np.stack([2*ka*k1(ka*rr)*d[...,0]/rr/v,2*ka*k1(ka*rr)*d[...,1]/rr/v,-2j*(w/v)*(1-v*v)*k0(ka*rr)/v],-1)
def ballavg(b,w,v,r0,nt=240,nr=60):   # mean over the ball at 0 of the field of the line at b (|b|<r0): polar coordinates about the line
    th=(np.arange(nt)+.5)*2*pi/nt; e=np.stack([np.cos(th),np.sin(th)],-1); be=e@b
    rm=-be+np.sqrt(be**2+r0**2-b@b); x,g=leggauss(nr); u=(x+1)/2   # rho=rm*(1-(1-u)^2): end point sqrt
    rho=rm[:,None]*(1-(1-u)**2); jac=rm[:,None]*2*(1-u)*g/2
    p=b+rho[...,None]*e[:,None,:]; H=np.sqrt(np.maximum(r0**2-(p**2).sum(-1),0)); W=2*np.sin(w/v*H)/(w/v)
    F=Fline(rho[...,None]*e[:,None,:],w,v)
    return (F*(W*rho*jac)[...,None]).sum((0,1))*(2*pi/nt)/(4*pi/3*r0**3)
def fvec(Kp,w,v,b,r0,corr):           # sum over atoms of the plane, 2-dim Ewald; Kp (N,2) complex
    ka2=w*w*(1/v**2-1); q=Kp[:,None,:]+G2[None]; q2=(q*q).sum(-1)+ka2
    c=4*pi*np.exp(-q2/(4*E*E))/q2*np.exp(-1j*(q@b)); phi=c.sum(1); gr=1j*np.einsum('ng,nga->na',c,q)
    d=M2-b; R2=(d**2).sum(1); ph=np.exp(-1j*(Kp@M2.T)); X=E*E*R2
    a=0; da=0
    for j in range(8):
        co=(-ka2/4)**j/factorial(j)*E**(-2*j); a=a+co*expn(j+1,X); da=da-co*(expn(j,X) if j else np.exp(-X)/X)*E*E   # d/d(R^2)
    phi=phi+ph@a; gr=gr+ph@(2*d*da[:,None])
    F=np.concatenate([-gr/v,(-1j*(w/v)*(1-v*v)*phi/v)[:,None]],1)*s(w*r0)
    return F+corr
def D(n,w,v,b,r0,nphi=16,nt=48,T=None,hgt=.5):
    b=np.array(b,float); ainv=4*pi/3+4*pi/(n*n-1); ka=w*sqrt(1/v**2-1)
    corr=0
    if b@b<r0*r0: corr=ballavg(b,w,v,r0)-s(w*r0)*Fline(-b,w,v)
    s0=w*w*(n*n-1/v**2); x,g=leggauss(nt); th=pi*(x+1)/2
    # on the real axis without a zero the integrand is real: the arc has only to pass below the zero
    if s0>.3*w*w: T0,T1=.4*sqrt(s0),1.6*sqrt(s0); H=.6*sqrt(s0)
    else: T0,T1=0.,n*w; H=min(hgt*ka,T1/2)
    A=(T1-T0)/2; t=T0+A*(1-np.cos(th))-1j*H*np.sin(th); dt=(A*np.sin(th)-1j*H*np.cos(th))*pi/2*g
    tot=0
    for ph in (np.arange(nphi)+.31)*2*pi/nphi:
        d=np.array([np.cos(ph),np.sin(ph)])
        for c in range(0,nt,40):                    # small pieces: memory
            tc=t[c:c+40]; Kp=tc[:,None]*d; K=np.concatenate([Kp,np.full((len(tc),1),w/v)],1)
            f=fvec(Kp,w,v,b,r0,corr); fb=fvec(Kp.conj(),w,v,b,r0,corr).conj()
            sol=np.linalg.solve(ainv*I3-Mmat(K,w,r0),f[...,None])[...,0]
            tot+=((fb*sol).sum(1)*tc*dt[c:c+40]).sum()*2*pi/nphi
    return tot.imag/(4*pi**3)
