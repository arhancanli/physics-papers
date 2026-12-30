# Program 1, three-body part: helicity states, lower bound of the weight M = w S/4 on boxes for all q of an interval, Cholesky test of eigenvalues, cells.  numpy double precision
import numpy as np, sys, os, json, time, resource; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from p1_base import Phi, leggauss, grid, chans, rcells
from math import sqrt, pi
def jmat(j2): # d^j(beta) through eigen-decomposition of J_y ; basis m=j..-j ; returns function
    d=j2+1; m=np.array([(j2-2*i)/2 for i in range(d)]); jp=np.diag(np.sqrt((j2/2-m[1:])*(j2/2+m[1:]+1)),1); Jy=(jp-jp.T)/(2j); w,U=np.linalg.eigh(Jy); w=np.round(2*w)/2
    return lambda b: np.real((U*np.exp(-1j*b*w))@U.conj().T)
_D={}
def dmat(j2,b):
    if j2 not in _D: _D[j2]=jmat(j2)
    return _D[j2](b)
def orth(ch): # rotate the two strength functions of one pair wave so that <g1,k^-2 g2>=0 (sum |g><g| unchanged)
    kq,wq=grid(300,1.5); f=lambda c:np.concatenate([kq**l*(np.exp(-np.outer(c['al'],kq*kq)).T@c['c'][n]) for n,l in enumerate(c['ls'])]); W=lambda c:np.tile(wq,len(c['ls']))
    for i in range(len(ch)):
        for j in range(i):
            if ch[i]['name']==ch[j]['name']:
                a,b=f(ch[j]),f(ch[i]); w=W(ch[i]); M=np.array([[a@(w*a),a@(w*b)],[a@(w*b),b@(w*b)]]); e,U=np.linalg.eigh(M); t=np.arctan2(U[1,1],U[0,1]); c_,s_=np.cos(t),np.sin(t); c_,s_=(c_,s_) if c_>0 else (-c_,-s_); u,v=ch[j]['c'].copy(),ch[i]['c'].copy(); ch[j]['c']=c_*u+s_*v; ch[i]['c']=-s_*u+c_*v
    return ch
class Sys:
    def __init__(s,names=None):
        s.ch=orth(chans(names)); s.nc=len(s.ch); s.ps=[(i,M) for i,c in enumerate(s.ch) for M in range(-c['J'],c['J']+1)]; s.st=[(i,M,t) for i,M in s.ps for t in (1,-1)]; s.ns=len(s.st)
        s.c=np.array([x[0] for x in s.st]); s.m2=np.array([2*x[1]+x[2] for x in s.st]); s.ip=np.array([s.ps.index((x[0],x[1])) for x in s.st]); s.sp=np.array([(1-x[2])//2 for x in s.st])
        s.pa=np.array([s.st.index((i,-M,-t)) for i,M,t in s.st]); s.eta=np.array([(-1)**(s.ch[i]['ls'][0]+s.ch[i]['J']-M+(1-t)//2+(2*M+t-1)//2) for i,M,t in s.st]); s.pos=np.where(s.m2>0)[0]
    def rot(s,b): # block matrix <M''s''|R_y(b)|M's'>
        R=np.zeros((s.ns,s.ns)); h=dmat(1,b)
        for i,c in enumerate(s.ch):
            I=np.where(s.c==i)[0]; dj=dmat(2*c['J'],b)
            for A in I:
                for B in I: R[A,B]=dj[c['J']-s.st[A][1],c['J']-s.st[B][1]]*h[s.sp[A],s.sp[B]]
        return R
KE=[0.]+[2.**-m for m in range(16,1,-1)]+[.5,.72,1.,1.4,2.,2.8,4.,5.6,8.,11.,15.,20.,26.,33.,42.] # composite Gauss rule, 16 nodes per cell; uniform error bound for all kappa: t_quadrature.py
def _comp(e,n): x,w=leggauss(n); return np.concatenate([(a+b)/2+(b-a)/2*x for a,b in zip(e[:-1],e[1:])]),np.concatenate([(b-a)/2*w for a,b in zip(e[:-1],e[1:])])
kq,wq=_comp(KE,16)
TMAX,NTAB=1e5,2200; TAILRULE=True # control in t_weight.py: TMAX=400 with TAILRULE=False gives a wrong weight bound for large q, which the test must find
class Env: # lower bounds of w S/4 on boxes, all q in [q1,q2]
    def __init__(s,sy,cw,tau=.3):
        g=[[kq**l*(c['c'][n][:,None]*np.exp(-np.outer(c['al'],kq*kq))).sum(0) for n,l in enumerate(c['ls'])] for c in sy.ch]; s.nc=sy.nc; s.cw=cw; s.tau=tau; s.ch=sy.ch
        s.gg={(i,j):sum(u*v for u,v in zip(g[i],g[j]))*wq for i in range(s.nc) for j in range(i,s.nc) if sy.ch[i]['name']==sy.ch[j]['name']}; s.D0=np.array([1-s.gg[i,i].sum() for i in range(s.nc)]); s.t2=np.concatenate([[0],np.geomspace(1e-7,TMAX,NTAB)])
        assert s.D0.min()>.0243 or os.environ.get('STRENGTH'), 'D(0) is not positive' # then S>=D(0)>0 on every box
        s.H={k:np.array([(v/(kq**2+t)).sum() for t in s.t2]) for k,v in s.gg.items()}
    def inv(s,r1,r2,x1,x2,q1,q2):
        """upper bound of the diagonal of 4 (wS)^-1 on r in [r1,r2], cos in [x1,x2] (arrays), q in [q1,q2]; shape [c,len(x1)]"""
        k2=.75*r2*r2+2*q2*q2/3; i=int(np.searchsorted(s.t2,k2)); fT=1.
        # H(t)=int g g^T/(k^2+t) decreases: entry i has t2[i]>=k2, so H[i]<=H(k2). Beyond the table (T=last entry): 1/(k^2+t)>=(T/t)/(k^2+T), so H(t)>=(T/t)H(T): the bound holds for EVERY q
        if i>=len(s.t2): i=len(s.t2)-1; fT=s.t2[-1]/k2 if TAILRULE else 1.
        y1,y2=2*q1/3,2*q2/3; f=lambda r,y:r*r+y*y+2*r*y*x1
        P2=np.minimum.reduce([f(r1,np.clip(-r1*x1,y1,y2)),f(r2,np.clip(-r2*x1,y1,y2)),f(np.clip(-y1*x1,r1,r2),y1),f(np.clip(-y2*x1,r1,r2),y2)]); P2=np.maximum(P2,0)
        lo,hi=r1/q2,(r2/q1 if q1>0 else 1e9); rr=np.clip(x2/3,lo,hi); z=rr*rr+1/9-2/3*rr*x2; w=1+s.cw*(1-2/(z+1)) if s.cw>=0 else None
        # S >= D0 + (P2min/2) H(kappa2max) as matrices (H decreasing in kappa^2 in the operator sense); D0 diagonal after orth()
        nx=len(x1); O=np.zeros((s.nc,s.nc,nx)); u=np.zeros((s.nc,nx))
        for c in range(s.nc):
            pr=[k for k in s.H if c in k and k[0]!=k[1]]
            if not pr: O[c,c]=4/(w*(s.D0[c]+P2/2*fT*s.H[c,c][i])); u[c]=O[c,c]; continue
            (i1,i2)=pr[0]
            if c!=i1: continue
            A=s.D0[i1]+P2/2*fT*s.H[i1,i1][i]; B=s.D0[i2]+P2/2*fT*s.H[i2,i2][i]; F=P2/2*fT*s.H[i1,i2][i]; dt=(A*B-F*F)*w/4; O[i1,i1]=B/dt; O[i2,i2]=A/dt; O[i1,i2]=O[i2,i1]=-F/dt; u[i1]=O[i1,i1]+abs(O[i1,i2])*s.tau; u[i2]=O[i2,i2]+abs(O[i1,i2])/s.tau
        return O,u
    def beyond(s,rmax,X,q1,q2):
        """upper bound of diag 4 (wS)^-1 for ALL a>=rmax: needs rmax>=2 q2/3. For c<=0 P^2/(k^2+kappa^2) increases with a>=2q/3 (derivative ~ 2k^2(a-s|c|)+1.5s(as+a^2|c|-2s^2|c|)>=0, s=2q/3), for c>0 use P^2>=a^2+s^2 (c=0); w increases with a>=q/3"""
        assert rmax>=2*q2/3; return s.inv(rmax,rmax,np.minimum(X[:-1],0.),X[1:],q1,q2)[1].max(1)
    def raw_check(s,q1,q2,rmax,nr=300,nx=8,seed=1):
        """control: raw values of 4 (wS)^-1 (own quadrature at the exact kappa^2, no table) against the box bound; returns the largest violation, <=0 if the bound holds at all samples"""
        rng=np.random.default_rng(seed); z,v=leggauss(16); br=[0,.05,.2,.5,1,1.7,2.5,4,6,9,13,18,25,36]; k=np.concatenate([(a+b)/2+(b-a)/2*z for a,b in zip(br[:-1],br[1:])]); wk=np.concatenate([(b-a)/2*v for a,b in zip(br[:-1],br[1:])]); g=[np.array([k**l*(np.exp(-np.outer(k*k,c['al']))@c['c'][n]) for n,l in enumerate(c['ls'])]) for c in s.ch]; worst=-9.; where=None
        for m in range(nr):
            r1=rng.uniform(0,rmax) if m%2 else min(rmax,abs(2*q2/3*(1+.15*rng.normal()))); r2=r1+rng.uniform(.0005,.06)*max(.05,min(1,r1)); x1=np.minimum(.98,-1+rng.exponential(.3,nx)*(rng.random(nx)<.9)); x2=np.minimum(1,x1+rng.uniform(1e-4,.05,nx)); O=s.inv(r1,r2,x1,x2,q1,q2)[0]
            Q=q1+(q2-q1)*rng.choice([0,1,rng.random()]); a=r1+(r2-r1)*rng.choice([0,1,rng.random()]); c=np.where(rng.random(nx)<.5,x1,x2); P2=a*a+4*Q*Q/9+4*a*Q*c/3; y=a*a+Q*Q/9-2*a*Q*c/3; w=1+s.cw*(y-Q*Q)/(y+Q*Q) if Q>0 else 1+s.cw+0*y; t=.75*a*a+2*Q*Q/3
            for i in range(s.nc):
                for j in [i]+[j for j in range(i+1,s.nc) if (i,j) in s.H]:
                    if j==i and any((h,i) in s.H or (i,h) in s.H for h in range(s.nc) if h!=i): continue
                    I=[i] if j==i else [i,j]; Hm=np.array([[((g[u]*g[v_]).sum(0)*wk/(k*k+t)).sum() for v_ in I] for u in I]) if t>0 else None
                    if t==0: continue
                    Dm=np.array([[(u==v_)-((g[u]*g[v_]).sum(0)*wk).sum() for v_ in I] for u in I])
                    for n in range(nx):
                        raw=np.linalg.inv(Dm+P2[n]/2*Hm)*4/w[n]; e=np.linalg.eigvalsh(np.linalg.solve(np.linalg.cholesky(O[np.ix_(I,I)][:,:,n]),np.linalg.solve(np.linalg.cholesky(O[np.ix_(I,I)][:,:,n]),raw).T))[-1]-1
                        if e>worst: worst=e; where=(round(float(a),3),round(float(c[n]),4),I[0])
        return worst,where
# verified upper bound of the largest eigenvalue: Cholesky of (th-c)I-A runs to the end => A<=th (Rump, BIT 46 (2006) 433: c>=gamma_(n+1)/(1-gamma_(n+1)) trace), whatever the eigenvalue routine did
UR=2.**-53
def lam_top(A,extra=0.):
    n=A.shape[0]; v=float(np.linalg.eigvalsh(A)[-1]); d=np.diag(A).copy(); step=1e-10*(1+abs(v))
    while True:
        th=v+step; tr=float(np.abs(th-d).sum()); c=4*(n+3)*UR*tr; B=-A; B[np.arange(n),np.arange(n)]=(th-d)-c
        if (th-d).min()>c:
            try: np.linalg.cholesky(B); return th+extra+4*UR*abs(th)
            except np.linalg.LinAlgError: pass
        step*=4
        if step>1: return 9.
def xboxes(f=1):
    e=np.concatenate([[-1],-1+np.geomspace(2e-4,.8,34*f),np.linspace(-.2,1,16*f+1)[1:]]); return e
def cells(q,rmax,grow=.75,h=1.1,s0=.35,r0=0.):
    """cell edges: anchors .35q, 2q/3, q, then growth by at most 75 per cent and at most h; between anchors at most h. r0>0: first edge r0 (region below r0 estimated separately)"""
    if r0>0:
        e=[r0]
        while e[-1]<rmax: e.append(e[-1]+min(h,grow*e[-1]))
        i=[k for k,z in enumerate(e) if z<rmax/2][-1]; f=(rmax-e[i])/(e[-1]-e[i]); return np.array(e[:i]+[e[i]+(z-e[i])*f for z in e[i:]])
    s=max(q,.003); an=[0.]+[z for z in (s0*s,2*s/3,s) if z<rmax-.6]; e=[0.]
    for a,b in zip(an[:-1],an[1:]): m=int(np.ceil((b-a)/h-1e-9)); e+=[a+(b-a)*(k+1)/m for k in range(m)]
    k0=len(e)-1
    while e[-1]<rmax-1e-9: e.append(e[-1]+min(h,grow*e[-1]))
    f=(rmax-e[k0])/(e[-1]-e[k0]); return np.array(e[:k0]+[e[k0]+(z-e[k0])*f for z in e[k0:]])
