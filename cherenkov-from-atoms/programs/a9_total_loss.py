# total loss (all frequencies below the first umklapp) of the crystal of ONE-LINE atoms alpha = beta/(w0^2-w^2): residues in Lambda=w^2 at fixed K_perp,
# against the limit formula (Fermi 1940 with zero of eps w_L and transversal frequency w_1). Floating point.
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from math import pi,sqrt,log
from a1_static import TE,H
from crystal import ghball,lat
GD=lat(6); GD=GD[(GD**2).sum(1)>0]
r=np.arange(-25,26); GP=2*pi*np.array(np.meshgrid(r,r,indexing='ij')).reshape(2,-1).T
def M(K,w,r0):
    Q=K+GD; q2=(Q**2).sum(1); c=ghball(np.sqrt(q2)*r0)**2/(q2-w*w); k2=K@K; h=float(ghball(np.array([sqrt(k2)*r0]))[0])**2
    P=np.eye(3)-np.outer(K,K)/k2
    return TE(K)-H(K[None])[0]+4*pi*w*w*(c.sum()*np.eye(3)-np.einsum('i,ij,ik->jk',c/q2,Q,Q)+h*P/(k2-w*w))
def f(Kp,w,v,b,r0):
    k=np.column_stack([Kp+GP,np.full(len(GP),w/v)]); k2=(k**2).sum(1); e=-k/v; e[:,2]+=w
    return ((4j*pi*ghball(np.sqrt(k2)*r0)/(k2-w*w)*np.exp(-1j*(GP@b)))[:,None]*e).sum(0)
def nodes(kmin,nr,na):               # polar nodes of the square zone, logarithmic radius
    x,wx=np.polynomial.legendre.leggauss(nr); out=[]
    for a in (np.arange(na)+.31)*2*pi/na:
        d=np.array([np.cos(a),np.sin(a)]); R=pi/max(abs(d)); L=log(R/kmin); u=(x+1)/2*L
        out+=[(kmin*np.exp(t)*d,(kmin*np.exp(t))**2*w_*L/2*2*pi/na) for t,w_ in zip(u,wx)]
    return out
def loss(w0,b0st,v,b,r0,nr=28,na=8,split=None):
    beta=w0*w0/(b0st+4*pi/3); tot=short=0; ph=0; lo=hi=None
    kmin=w0*1e-2
    for Kp,wt in nodes(kmin,nr,na):
        N=lambda L: (w0*w0-L)/beta*np.eye(3)-M(np.array([*Kp,sqrt(L)/v]),sqrt(L),r0)
        for j in range(3):           # eigenvalues of N decrease in Lambda
            a,c=1e-9*w0*w0,w0*w0+beta*(4*pi/3+4*pi*(1+v*v/(1-v*v)))
            if np.linalg.eigvalsh(N(a))[j]<0: continue
            for _ in range(4):
                m=(a+c)/2
                if np.linalg.eigvalsh(N(m))[j]>0: a=m
                else: c=m
            L=(a+c)/2
            for _ in range(25):
                lam,U=np.linalg.eigh(N(L)); u=U[:,j]; h=1e-4*L; g=u@((N(L+h)-N(L-h))/(2*h))@u
                if lam[j]>0: a=max(a,L)
                else: c=min(c,L)
                Ln=L-lam[j]/g; Ln=Ln if a<Ln<c else (a+c)/2
                if abs(Ln-L)<1e-9*L: break
                L=Ln
            val=wt/(4*pi*pi)*abs(np.vdot(u,f(Kp,sqrt(L),v,b,r0)))**2/(2*abs(g))
            tot+=val
            if split and np.hypot(*Kp)>split: short+=val; lo=min(lo or 9,sqrt(L)/w0); hi=max(hi or 0,sqrt(L)/w0)
    return tot,short,lo,hi,beta
def lnkap2(b,r0,nr=28,na=8,k0=1e-3):  # constant of the lattice: ln kappa_b^2
    s=0
    for Kp,wt in nodes(k0,nr,na):
        k=Kp+GP; k2=(k**2).sum(1); p=((ghball(np.sqrt(k2)*r0)/k2*np.exp(-1j*(GP@b)))[:,None]*k).sum(0); s+=wt*(abs(p)**2).sum()
    return s/pi+log(k0*k0)
def formula(w0,b0st,v,lk):
    beta=w0*w0/(b0st+4*pi/3); wp2=4*pi*beta; w12=w0*w0-4*pi*beta/3; wL2=w12+wp2; g2=1/(1-v*v); eps0=1+wp2/w12
    if v*v*eps0<=1: return wp2/(2*v*v)*(lk+log(v*v*g2/wL2)-v*v)
    return wp2/(2*v*v)*(lk+log(v*v/wp2)-w12/wp2*(1-v*v))
if __name__=='__main__':
    n0=1.5; b0=4*pi/(n0*n0-1); r0=.3
    for b in (np.array([.5,.5]),np.array([.3,.1])):
        lk=lnkap2(b,r0); print(f'path {b}: kappa_b = {np.exp(lk/2):.4f}  (again with more nodes {np.exp(lnkap2(b,r0,40,12)/2):.4f})',flush=True)
        for v in (.4,.9):
            for w0 in (.1,.05,.02):
                t,s,lo,hi,beta=loss(w0,b0,v,b,r0,split=.5); F=formula(w0,b0,v,lk); wp2=4*pi*beta
                print(f' v={v} w0={w0}: W/(q^2 wp^2/2v^2) = {t/(wp2/2/v/v):.4f}, formula {F/(wp2/2/v/v):.4f}, ratio {t/F:.4f}; part with K_perp>0.5: {s/t:.3f}, at frequencies {lo:.3f} to {hi:.3f} w0',flush=True)
    print('MB',round(guard.mem()))
