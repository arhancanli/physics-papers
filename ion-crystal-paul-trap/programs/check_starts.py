#!/usr/bin/env python3
# Floating point: what a displacement of 1 per cent means. usage: check_starts.py [orbits]
# (a) largest secular energy of a displacement at rest, over the rf phase, against the certified factors cu of the tables (arguments CELL files: every trap is looked up in its cell);
# (b) true motions (exact Coulomb force, no expansion) after a displacement of 1 per cent at rest: largest distance from the crystal during 3000 rf periods.
import sys, os, glob, numpy as np
from fractions import Fraction as Fr
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here)
from guard import guard; guard()
from scipy.integrate import solve_ivp
def fl(A,q):
    f=lambda t,y:[y[1],-(A+2*q*np.cos(2*t))*y[0],y[3],-(A+2*q*np.cos(2*t))*y[2]]
    s=solve_ivp(f,(0,np.pi),[1,0,0,1],t_eval=np.linspace(0,np.pi,1001),rtol=1e-11,atol=1e-13,method="DOP853").y
    w,v=np.linalg.eig(np.array([[s[0,-1],s[2,-1]],[s[1,-1],s[3,-1]]])); k=int(np.argmax(w.imag)); X=v[0,k]*s[0]+v[1,k]*s[2]; V=v[0,k]*s[1]+v[1,k]*s[3]; W=np.imag(np.conj(X[0])*V[0])
    b=abs(np.angle(w[k]))/np.pi; N=b/(2*abs(W)); return b,N*(abs(V)**2).max(),N*(abs(X)**2).max(),int(np.argmax(abs(V)))*np.pi/1000
D=sys.argv[1]; cells={}
for p in "AB": cells[p]=[(tuple(map(Fr,l.split()[1:5])),float(l.split()[8]),float(l.split()[10])) for f in glob.glob(D+"/"+p+"[1-4]_*.txt") for l in open(f) if l.startswith("CELL")]
rng=np.random.default_rng(5); R={"A":[9,0],"B":[9,0]}; bad=0; lo=9; hi=0
for i in range(300):
    q=rng.uniform(.1,.4); k=rng.uniform(.0125,.1); d=rng.uniform(0,.04); az=k*q*q; x=fl(-1.5*az+d*q*q,q); y=fl(-1.5*az-d*q*q,-q); cu=max(x[1],y[1],1.5*az); cv=max(x[2],y[2],.5); s=.01*np.sqrt(cu/(1.5*az)); lo=min(lo,s); hi=max(hi,s)
    for p in "AB":
        for c,a,b in cells[p]:
            if c[0]<=q<=c[1] and c[2]<=az<=c[3]: R[p][0]=min(R[p][0],a/cu,b/cv); R[p][1]=max(R[p][1],a/cu); bad+=(a<cu*(1-1e-9))+(b<cv*(1-1e-9))
print("300 traps: size of a displacement of 0.01 at rest (worst direction and phase) from %.4f to %.4f"%(lo,hi)); print("certified / true secular energy of a displacement: program A %.3f to %.3f, program B %.3f to %.3f; violations %d"%(*R["A"],*R["B"],bad))
worst=0
for q,k,d in ((.23,.053,0.),(.2,.0125,.04),(.2,.1,.04),(.4,.0125,.04),(.4,.1,.04)):
    az=k*q*q; ax,ay=-az/2+d*q*q,-az/2-d*q*q; t0=fl(-1.5*az+d*q*q,q)[3]; top=0
    def rhs(t,y):
        x,w,z=y[0],y[1],1+y[2]; r3=(x*x+w*w+z*z)**1.5; c=2*q*np.cos(2*t); return [y[3],y[4],y[5],-(ax+c)*x+az*x/r3,-(ay-c)*w+az*w/r3,-az*z+az*z/r3]
    for e in ((1,0,0),(0,1,0),(0,0,1),(.7071,.5,.5)):
        s=solve_ivp(rhs,(t0,t0+3000*np.pi),[.01*e[0],.01*e[1],.01*e[2],0,0,0],method="DOP853",rtol=1e-10,atol=1e-13,t_eval=np.linspace(t0,t0+3000*np.pi,60001)).y; m=np.sqrt(s[0]**2+s[1]**2+s[2]**2); top=max(top,m.max())
    print("q %.2f kappa %.4f delta %.2f q^2: displaced by 0.01 at rest, worst phase: largest distance from the crystal in 3000 rf periods %.4f"%(q,k,d,top)); worst=max(worst,top)
print("RESULT check_starts","OK" if bad==0 and worst<.05 else "FAIL")
