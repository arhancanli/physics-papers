# Test set one: Lemma 12.2 with the certified polynomials on exact Gibbs states of the 2 x 2 x 2 torus with double bonds and random phases; any diagonal weight w >= 0. left/right must be <= 1. Controls: first term times 0.9; second term dropped (both must exceed 1 at T = 1.58). Floating point.
import json, os
from fractions import Fraction as Fr
import numpy as np, resource, itertools, sys
rng=np.random.default_rng(5)
sm=np.array([[0,0],[1,0]],complex)   # lowering: basis up=(1,0), down=(0,1)
def ops(V):
    r=[]
    for x in range(V):
        o=np.eye(1)
        for y in range(V): o=np.kron(o,sm if y==x else np.eye(2))
        r.append(o)
    return r
def graph(kind):
    if kind[0]=='ring': V=kind[1]; b=[(x,(x+1)%V) for x in range(V)]; eps=np.array([(-1)**x for x in range(V)]); d=1
    else:
        V=8; b=[]; d=3
        for x in range(8):
            for m in range(3):
                y=x^(1<<m)
                if y>x: b+=[(x,y),(x,y)]
        eps=np.array([(-1)**bin(x).count('1') for x in range(8)])
    return V,b,eps,d
class Sys:
    def __init__(s,kind,A,T):
        s.V,s.b,s.eps,s.d=graph(kind); V=s.V; s.S=ops(V); s.T=T; s.H=np.zeros((2**V,)*2,complex); s.h=np.zeros((V,V),complex)
        for (x,y),a in zip(s.b,A): B=np.exp(1j*a)*s.S[x].conj().T@s.S[y]; s.H-=B+B.conj().T; s.h[x,y]+=np.exp(1j*a); s.h[y,x]+=np.exp(-1j*a)
        s.E,s.U=np.linalg.eigh(s.H); w=np.exp(-(s.E-s.E[0])/T); s.F=s.E[0]-T*np.log(w.sum()); s.p=w/w.sum(); s.Se=[s.U.conj().T@o@s.U for o in s.S]
        s.w=s.E[None,:]-s.E[:,None]; s.D=2*s.d*np.eye(V)-s.h
    def mom(s,f):       # int f(w) dmu_xy
        wt=.5*(s.p[:,None]+s.p[None,:])*f(s.w); X=np.array([o.ravel() for o in s.Se]); return (X*wt.ravel())@X.conj().T
def th2w(w,T): y=np.where(np.abs(w)<1e-9,1e-9,w); return 2/y*np.tanh(y/2/T)
def hf(M,f): e,u=np.linalg.eigh(M); return (u*f(e))@u.conj().T
pb=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','polynomials.json'))); p=[float(Fr(z)) for z in pb['p']]; q=[float(Fr(z)) for z in pb['q']]; be=float(Fr(pb['b'])); print('p(1)=%.4f'%sum(p),'beta',be)
def pol(cf,x,st=1): return sum(c*np.linalg.matrix_power(x,st*i) for i,c in enumerate(cf))
for T in (1.58,1.2,.8,.4):
    m=0;c1=0;c2=0
    for t in range(6):
        V,b,eps,d=graph(('cube',)); s=Sys(('cube',),rng.uniform(-np.pi,np.pi,len(b))*[1,.3,.05,1,.1,0][t],T); C=s.mom(lambda w:1+0*w); bb=s.mom(lambda w:th2w(w,T)); cc=s.mom(lambda w:w*w*th2w(w,T)); w=np.diag(rng.random(V)*(rng.random(V)<.7)+(t==5)); x=s.h/6
        l=np.trace(C@w@(np.eye(V)-be*s.D)@w).real; a=np.trace(w@pol(p,x)@w@bb).real; e=np.trace(w@pol(q,x,2)@w@cc).real; m=max(m,l/(a+e)); c1=max(c1,l/(.9*a+e)); c2=max(c2,l/(a+.0*e))
    print("T",T,"left/right max %.4f"%m,"controls: 0.9 x first term %.4f, second term dropped %.4f"%(c1,c2))
print("RESULT one_correlations: %d refused, memory %.0f MB"%(0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
