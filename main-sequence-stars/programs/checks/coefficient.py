#!/usr/bin/env python3
"""Floating-point check (no proof) of the numbers of the onset: M*, b, c, b/c and the coefficients of (M-M*)^2 in ln Tc and of
(M-M*)^(7/2) in ln R and ln L (Proposition 5.5 of the paper).  Written from the formulas of the paper only; it shares no code with
programs A, B and C.  Double precision, Runge-Kutta of order 8, all derivatives by the complex step."""
import numpy as np
from scipy.integrate import solve_ivp
pi=np.pi; G=6.6743e-8; cl=2.99792458e10; a=7.565733e-15; Rg=8.314462618e7; Ms=1.98841e33; Ls=3.828e33; Rs=6.957e10; sig=a*cl/4
X,Z=0.70,0.02; mu=1/(2*X+0.75*(1-X-Z)+Z/2); H=1e-30
def state(p,t):
    P,T=np.exp(p),np.exp(t); Pr=a*T**4/3; Pg=P-Pr; rho=mu*Pg/(Rg*T); z=Pr*(4*P+Pg)/Pg**2; return P,T,Pg,rho,(1+z)/(2.5+4*z)
def kappa(rho,T):
    kb=4.34e25*Z*(1+X)*rho*T**-3.5/(2.82*(rho*(1+X))**0.2); kf=3.68e22*(1-Z)*(1+X)*rho*T**-3.5; kh=2.5e-31*(Z/0.02)*rho**0.5*T**9
    return 1/(1/kh+1/(0.2*(1+X)+kb+kf))
def eps(rho,T):
    q=(T/1e6)**(1/3.); return 2.38e6*rho*X*X/q**2*(1+.0123*q+.0109*q*q+.0009*q**3)*np.exp(-33.80/q)+8.67e27*rho*X*Z/2/q**2*(1+.0027*q-.00778*q*q-.000149*q**3)*np.exp(-152.28/q)
def grads(p,t,lm):   # lm = L/m in erg/(g s)
    P,T,Pg,rho,ga=state(p,t); return 3*kappa(rho,T)*lm*P/(16*pi*a*cl*G*T**4),ga,rho,P,T
def inner(s,y,core):  # s=ln x, x=(r/Rs)^2, y=(ln P, ln T, m/r^3, L/r^3) in units Ms/Rs^3 and Ls/Rs^3
    x=np.exp(s); gr,ga,rho,P,T=grads(y[0],y[1],y[3]/y[2]*Ls/Ms); dp=-G*Ms/Rs/2*y[2]*rho/P*x; d=4*pi*rho*Rs**3/Ms
    return np.array([dp,dp*(ga if core else gr),d/2-1.5*y[2],d*eps(rho,T)*Ms/Ls/2-1.5*y[3]])
def gfun(p,t,lm): gr,ga,*_=grads(p,t,lm); return gr/ga-1
def outer(t,y,conv):  # y=(ln P, ln(r/Rs), m/Ms, L/Ls)
    gr,ga,rho,P,T=grads(y[0],t,y[3]/y[2]*Ls/Ms); r=np.exp(y[1])*Rs; n=ga if conv else gr; dr=-r*P/(G*y[2]*Ms*rho)/n; dm=4*pi*r**3*rho*dr/Ms; return np.array([1/n,dr,dm,dm*eps(rho,T)*Ms/Ls])
def centre(p,t):
    P,T,Pg,rho,ga=state(p,t); d=4*pi*rho*Rs**3/Ms/3; return np.array([p,t,d,d*eps(rho,T)*Ms/Ls])
opt=dict(method='DOP853',rtol=2e-13,atol=1e-14); X1=1e-10; SM=2*np.log(0.165)
def shoot(u,M):       # u=(ln Pc, ln Tc, ln R, ln L), radiative law in the whole inner part; returns inner minus outer state
    y=centre(u[0],u[1]).astype(complex); y[:2]+=inner(np.log(X1),y,0)[:2]; s=solve_ivp(inner,(np.log(X1),SM),y,args=(0,),**opt); yi=s.y[:,-1]
    r=np.exp(u[2])*Rs; T=(np.exp(u[3])*Ls/(4*pi*r*r*sig))**.25; f=lambda w:np.log(kappa(mu*np.exp(w)/(Rg*T),T))+w-np.log(2*G*M*Ms/(3*r*r)); w=complex(11.0)
    for _ in range(60): d=(f(w+1e-6)-f(w-1e-6))/2e-6; w=w-f(w)/d
    t=np.log(T); yo=np.array([np.log(np.exp(w)+a*T**4/3),u[2],M,np.exp(u[3])],complex); te=yi[1]; t0=t.real; yo=yo-outer(t0,yo,0)*(t-t0); conv=0; edges=[]
    while True:
        ev=lambda t,y,c:gfun(y[0],t,y[3]/y[2]*Ls/Ms).real; ev.terminal=True; ev.direction=1 if not conv else -1
        s=solve_ivp(outer,(t0,te.real),yo,args=(conv,),events=ev,**opt); yo=s.y[:,-1]; t0=s.t[-1]
        if s.status==1: conv=1-conv; edges.append((np.exp(t0),np.exp(yo[1].real))); continue
        break
    yo=yo+outer(t0,yo,0)*(te-t0); x32=np.exp(1.5*SM); return np.array([yi[0],SM/2,yi[2]*x32,yi[3]*x32])-yo,edges
def jac(u,M):
    J=np.zeros((4,5)); v=np.array(list(u)+[M],complex); F,_=shoot(v[:4],v[4])
    for j in range(5): q=v.copy(); q[j]+=1j*H; J[:,j]=shoot(q[:4],q[4])[0].imag/H
    return F.real,J
def g0(p,t): y=centre(p,t); return gfun(y[0],y[1],y[3]/y[2]*Ls/Ms)
u=np.array([39.6326,16.5984,0.1568,0.6109]); M=1.3184
for it in range(8):
    F,J=jac(u,M); gg=np.array([g0(u[0]+1j*H,u[1]).imag/H,g0(u[0],u[1]+1j*H).imag/H]); A=np.zeros((5,5)); A[:4]=J; A[4,:2]=gg; d=np.linalg.solve(A,np.r_[F,g0(u[0],u[1])]); u=u-d[:4]; M-=d[4]
    if abs(d).max()<3e-13: break
print('M* %.10f  u* %.12f %.12f %.12f %.12f  last correction %.1e'%(M,*u,abs(d).max())); print('L %.10f R %.10f Tc %.3f'%(np.exp(u[3]),np.exp(u[2]),np.exp(u[1])))
F,J=jac(u,M); du=np.linalg.solve(J[:,:4],-J[:,4]); b=gg@du[:2]
# slope of g at the centre: x-derivatives of (p,t) from the equations, of the averages with weight 1/5
y=centre(u[0],u[1]); gr,ga,rho,P,T=grads(y[0],y[1],y[3]/y[2]*Ls/Ms); dp=-G*Ms/Rs/2*y[2]*rho/P; dt=dp*gr; dens=lambda p,t:(lambda s:np.array([4*pi*s[3]*Rs**3/Ms,4*pi*s[3]*Rs**3/Ms*eps(s[3],s[1])*Ms/Ls]))(state(p,t)); dav=dens(u[0]+1j*H*dp,u[1]+1j*H*dt).imag/H/5
c=-gfun(u[0]+1j*H*dp,u[1]+1j*H*dt,(y[3]+1j*H*dav[1])/(y[2]+1j*H*dav[0])*Ls/Ms).imag/H; K0=ga*abs(dp)*c; dT=dens(u[0],u[1]+1j*H).imag/H; kap=-4/105*K0*dT
print('k %.8f  b %.9f  c %.8f  b/c %.10f  grad_ad %.8f'%(M*du[3],b,c,b/c,ga)); print('coefficient of (M-M*)^2 in ln Tc %.8f'%(-K0/2*(b/c)**2))
# singular solution (x^(-1/2) alpha, x^(-3/2) beta), alpha=-2 A12 beta at the centre; errors of the start only add regular solutions
def both(s,z):
    y,al,be=z[:4],z[4:6],z[6:8]; x=np.exp(s); D=np.r_[al*x,be]; f=inner(s,y+1j*H*D,0); g=f.imag/H   # derivative along (x alpha, beta), divided by x for the first two rows
    return np.r_[f.real,al/2+g[:2]/x,g[2:]+1.5*be]
y=centre(u[0],u[1]); s0=np.log(X1); y[:2]+=inner(s0,y,0)[:2]; A12=np.array([[inner(s0,y+1j*H*e,0).imag[i]/H/X1 for e in np.eye(4)[2:]] for i in (0,1)]); s=solve_ivp(both,(s0,SM),np.r_[y,-2*A12@kap,kap],**opt); z=s.y[:,-1]; x=np.exp(SM); w=np.r_[z[4:6]/np.sqrt(x),z[6:8]]
yo=np.array([z[0],SM/2,z[2]*x**1.5,z[3]*x**1.5]); f=outer(z[1],yo,0); W=np.array([w[0],0,w[2],w[3]])-f*w[1]; e=np.linalg.solve(J[:,:4],-W); q=(b/c)**3.5
print('coefficient of (M-M*)^(7/2): ln R %.8f  ln L %.8f'%(e[2]*q,e[3]*q)); ok=abs(e[2]*q+0.0895952508)<2e-7 and abs(e[3]*q-1.4487960051)<2e-6 and abs(M-1.31839635710)<2e-9
print('RESULT',ok,'coefficient check')
