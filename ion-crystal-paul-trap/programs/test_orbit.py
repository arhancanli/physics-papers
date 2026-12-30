#!/usr/bin/env python3
# CONTROL (floating point): the true equation of motion (exact Coulomb force, no expansion) is integrated; the polynomial J of degree n (from nf.cpp) must be constant up to its remainder, better and better with n.
# usage: test_orbit.py FLOQUETFILE JFILE qz=0 parameters: ax ay az q ; r = relative size of the start ; periods
import sys, os, numpy as np
if os.path.exists(os.environ.get("STOPFILE") or "/nonexistent/stop"): sys.exit("REFUSED: stop file")
from scipy.integrate import solve_ivp
ff,jf=sys.argv[1:3]; ax,ay,az,q=map(float,sys.argv[3:7]); r=float(sys.argv[7]); per=int(sys.argv[8]); bad=len(sys.argv)>9
L=open(ff).read().split("\n"); M=int(L[0]); b=[];X=[]
for j in range(3): v=list(map(float,L[1+j].split())); b.append(v[0]); X.append(np.array(v[1:]))
b=np.array(b); ms=np.arange(-M,M+1)
def PQ(t): # u=P eta+cc, p=(P'+i b P) eta+cc
    e=np.exp(2j*ms*t); return np.array([(x*e).sum() for x in X]),np.array([(1j*(b[k]+2*ms)*x*e).sum() for k,x in enumerate(X)])
def rhs(t,y):
    x,yy,z=y[0],y[1],1+y[2]; R3=(x*x+yy*yy+z*z)**1.5; c=2*np.cos(2*t)
    return [y[3],y[4],y[5],-(ax+q*c)*x+az*x/R3,-(ay-q*c)*yy+az*yy/R3,-az*z+az*z/R3]
J=[l.split() for l in open(jf)]; ex=np.array([list(map(int,l[1:7])) for l in J]); dg=np.array([int(l[0]) for l in J]); m=np.array([int(l[7]) for l in J]); co=np.array([float(l[8]) for l in J])
if bad: co=co.copy(); co[np.argmax(np.abs(co)*(dg==4))]*=1.01   # negative control: largest coefficient of degree 4 changed by 1 per cent
E=1.5*az*r*r; rng=np.random.default_rng(1); w=rng.normal(size=6).view(complex); w*=np.sqrt(E/np.sum(b*abs(w)**2))
P,Q=PQ(0.); y0=np.concatenate([2*(P*w).real,2*(Q*w).real])
T=np.pi*per; te=np.sort(rng.uniform(0,T,400)); s=solve_ivp(rhs,(0,T),y0,method="DOP853",rtol=1e-13,atol=1e-16,t_eval=te)
def ev(t,y):
    P,Q=PQ(t); eta=1j*(Q.conj()*y[:3]-P.conj()*y[3:]); H=np.sum(b*abs(eta)**2); v=np.empty(6,complex); v[0::2]=eta; v[1::2]=eta.conj()
    mo=np.prod(v[None,:]**ex,axis=1)*np.exp(2j*m*t)*co; return [H]+[H+mo[dg<=n].sum().real for n in range(3,dg.max()+1)]
A=np.array([ev(0.,y0)]+[ev(t,s.y[:,i]) for i,t in enumerate(s.t)]); print("start energy ok:",abs(A[0,0]/E-1)<1e-12,"r",r,"max|u|/r0 %.3f"%(np.abs(s.y[:3]).max()/r))
print("relative variation over",per,"rf periods: H2 %.2e"%((A[:,0].max()-A[:,0].min())/E)," ".join("J%d %.1e"%(n+2,(A[:,n].max()-A[:,n].min())/E) for n in range(1,A.shape[1])))
