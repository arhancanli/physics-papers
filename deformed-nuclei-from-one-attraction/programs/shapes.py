#!/usr/bin/env python3
"""Weak coupling, sd shell above the filled core of 16 nucleons: best Slater determinant for n = 1..23 (floating point).
pair attraction exp(-r^2/a^2) [(1-M) + M P_space]; a in oscillator lengths; a=0 contact, a=inf the r^4 limit.
usage: python3 -I -B shapes.py [STARTS]"""
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.guard()

import numpy as np, itertools, math, sys, time, resource
from scipy.optimize import minimize
Mx=0.; NS=int(sys.argv[1]) if len(sys.argv)>1 else 30
orb=[(0,0,0),(1,0,0),(0,1,0),(0,0,1),(2,0,0),(0,2,0),(0,0,2),(1,1,0),(1,0,1),(0,1,1)]; O=np.array(orb)
xg,wg=np.polynomial.hermite.hermgauss(12); H=np.array([np.ones_like(xg),math.sqrt(2)*xg,(2*xg*xg-1)/math.sqrt(2)])*np.pi**-.25
def gtab(lam):   # exact Gauss quadrature after rotating to relative/centre coordinates: exp(-lam (x-y)^2)
    t=np.zeros((3,)*4); s=1/math.sqrt(1+2*lam)
    X,R=np.meshgrid(xg,xg*s,indexing='ij'); x=(X+R)/math.sqrt(2); y=(X-R)/math.sqrt(2)
    h=lambda z:np.array([np.ones_like(z),math.sqrt(2)*z,(2*z*z-1)/math.sqrt(2)])
    hx,hy=h(x),h(y); w=np.outer(wg,wg)/math.pi
    return np.einsum('axr,bxr,cxr,dxr,xr->abcd',hx,hy,hx,hy,w,optimize=True)      # without the factor s per dimension
def ptab(e):
    w=np.outer(wg,wg)*np.subtract.outer(xg,xg)**e; P=np.einsum('ax,cx->acx',H,H).reshape(9,-1); return (P@w@P.T).reshape(3,3,3,3).transpose(0,2,1,3)
def pair(a):
    def prod(T3):
        r=1.
        for k in range(3): r=r*T3[k][np.ix_(O[:,k],O[:,k],O[:,k],O[:,k])]
        return r
    if a==math.inf:
        t={e:ptab(e) for e in (0,2,4)}; r=0
        for e in range(3):
            for f in range(3): r=r+prod([t[4] if e==f==k else (t[2] if e!=f and k in(e,f) else t[0]) for k in range(3)])
        return r
    if a==0:
        T=np.einsum('ax,bx,cx,dx,x->abcd',*[Hc]*4,wg/math.sqrt(math.pi)); return prod([T]*3)
    return prod([gtab(1/a**2)]*3)           # norm: v divided by (1+2lam)^(-3/2)
Hc=np.array([np.ones_like(xg),math.sqrt(2)*xg/math.sqrt(2),(2*(xg*xg/2)-1)/math.sqrt(2)])   # 4 functions, weight e^{-2x^2}: x -> x/sqrt2
QT=np.zeros((3,3,10,10))      # x_a x_b
x1=np.array([[0,1/math.sqrt(2),0],[1/math.sqrt(2),0,1],[0,1,0]]); x2=np.array([[.5,0,1/math.sqrt(2)],[0,1.5,0],[1/math.sqrt(2),0,2.5]])
for i in range(3):
    for j in range(3):
        m=1.
        for k in range(3): m=m*(x2 if i==j==k else (x1 if i!=j and k in(i,j) else np.eye(3)))[np.ix_(O[:,k],O[:,k])]
        QT[i,j]=m
QT=QT[:,:,4:,4:]; sv=np.array([1,1,1,0,0,0])/math.sqrt(3); Ps=np.outer(sv,sv); Pd=np.eye(6)-Ps
class Shell:
    def __init__(s,a):
        V=pair(a); w=1-Mx; W=w*V+Mx*V.transpose(0,1,3,2)
        D=np.einsum('acbc->ab',W[:,:4][:,:,:,:4]); X=np.einsum('accb->ab',W[:,:4][:,:,:4,:]); s.M=(4*D-X)[4:,4:]
        s.W=W[4:,4:,4:,4:]; s.Wd=s.W.transpose(0,2,1,3).reshape(36,36); s.Wx=s.W.transpose(0,3,2,1).reshape(36,36)   # [(a,c),(b,d)] ; [(a,d),(c,b)]
        s.es=sv@s.M@sv; s.ed=np.trace(Pd@s.M)/5
        c=np.trace(s.M)/6; s.M0=s.M-c*np.eye(6)
    def E(s,G,grad=False):      # G[a s, b t] 24x24 ; attraction relative to constants
        T=G.reshape(6,4,6,4); Gs=np.einsum('aibi->ab',T)
        dirf=(s.Wd@Gs.T.reshape(36)).reshape(6,6)                          # sum_{bd} W_{ab,cd} G_sp[d,b]
        Y=T.transpose(0,2,1,3).reshape(36,16)                              # G[c s, b t] -> (c,b),(s,t)
        ex=(s.Wx@Y).reshape(6,6,4,4)                                       # [a,d,s,t]
        h=np.kron(s.M0+dirf,np.eye(4))-ex.transpose(0,2,1,3).reshape(24,24)
        e=np.einsum('ab,ba->',np.kron(s.M0,np.eye(4)),G).real*.5+.5*np.einsum('ab,ba->',h,G).real
        return (e,h) if grad else e
def optimise(S,n,starts,rng):
    best=None; vals=[]
    def f(z):
        Z=(z[:24*n]+1j*z[24*n:]).reshape(24,n); q,r=np.linalg.qr(Z); G=q@q.conj().T; e,h=S.E(G,True)
        g=2*(h@q-q@(q.conj().T@h@q)); g=g@np.linalg.inv(r).conj().T
        return -e,-np.r_[g.real.ravel(),g.imag.ravel()]
    for k in range(starts):
        if k%3==0: Z=rng.normal(size=(24,n))+1j*rng.normal(size=(24,n))
        else:      # nested product start: random real orbitals, species filled in order, small noise
            U,_=np.linalg.qr(rng.normal(size=(6,6))); 
            if k%3==2: U=np.linalg.qr(np.c_[sv+.05*rng.normal(size=6),rng.normal(size=(6,5))])[0]
            Z=np.kron(U,np.eye(4))[:,:n]+.05*(rng.normal(size=(24,n))+1j*rng.normal(size=(24,n)))
        r=minimize(f,np.r_[Z.real.ravel(),Z.imag.ravel()],jac=True,method='L-BFGS-B',options=dict(maxiter=1500,maxfun=2500,ftol=1e-15,gtol=1e-10)); vals.append(-r.fun)
        if best is None or -r.fun>best[0]: best=(-r.fun,r.x)
    Z=(best[1][:24*n]+1j*best[1][24*n:]).reshape(24,n); q,_=np.linalg.qr(Z); return best[0],q@q.conj().T,sum(v>best[0]-1e-7*(1+abs(best[0])) for v in vals)
def shape(G):
    S_=np.einsum('aibi->ab',G.reshape(6,4,6,4)).real; n=np.trace(S_); ns=sv@S_@sv
    rd=S_-ns*Ps-(n-ns)/5*Pd; dev=np.linalg.norm(rd)
    Q=np.einsum('ijab,ab->ij',QT,S_); q=np.linalg.eigvalsh(Q-np.trace(Q)/3*np.eye(3)); t2=(q@q)
    if dev<1e-4: return 'ROUND',ns,q,None,dev
    if t2<1e-8: return 'no quadrupole, not round',ns,q,None,dev
    c=np.sqrt(6)*(q**3).sum()/t2**1.5; gam=math.degrees(math.acos(max(-1,min(1,c))))/3
    return ('prolate' if gam<.6 else 'oblate' if gam>59.4 else 'triaxial'),ns,q,gam,dev
def round_best(S,n):       # closed subshells: s with k species, d with m species (k,m = 0..4), any relative position of the species
    c=[]
    for k in range(5):
        for m in range(5):
            if k+5*m==n:
                for sh in range(0,5-max(k,m)+0):
                    a=np.diag([1.]*k+[0]*(4-k)); b=np.roll(np.diag([1.]*m+[0]*(4-m)),(sh,sh),(0,1)); c.append((S.E(np.kron(Ps,a)+np.kron(Pd,b)),k,m))
    return max(c) if c else None
t0=time.time(); rng=np.random.default_rng(11)
for Mx in (0.,.6):
    for a in (0,.5,.7,1.,1.4142135624,2.,3.,math.inf):
        S=Shell(a); sc=S.W[2,2,2,2]-S.W[0,2,0,2]; print(f"TABLE M={Mx} a={a:.4g} field 2s minus 1d {(S.es-S.ed)/sc:+.4f}",flush=True)
        for n in range(1,24):
            e,G,hit=optimise(S,n,NS,rng); k,ns,q,gam,dev=shape(G)
            print(f"  n={n:2d} A={16+n} {k:12s} gamma={'--' if gam is None else format(gam,'5.1f')} s-occ={ns:.3f} q/n={np.round(q/n,3)} hits {hit}/{NS}",flush=True)
print("CRITICAL exchange share, range a=1: general determinants just below and above the exact value of sd_exact.py")
for n,mc in ((2,.5727),(3,.5169),(4,.4611)):
    r=[]
    for Mx in (mc-.005,mc+.005):
        S=Shell(1.); e,G,hit=optimise(S,n,NS,rng); r.append(shape(G)[0])
    print(f"  n={n} below {r[0]} above {r[1]}")
print(f"RESULT done {time.time()-t0:.0f}s rss {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6:.0f} MB")
