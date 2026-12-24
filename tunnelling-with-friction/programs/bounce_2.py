# Bounce with ohmic friction. Method 2, written separately: periodic box of length X, cosine modes, |d/dt| = |omega|,
# Newton iteration in Fourier space; the box error is removed by Richardson extrapolation in X. Floating point.
import numpy as np
def V(k,q): return 0.5*q**2-0.5*q**3 if k=='cubic' else 3*q**2-3*q**3*np.exp(0.25-0.25*q**2)
def F(k,q): return q-1.5*q**2 if k=='cubic' else 6*q+np.exp(0.25-0.25*q**2)*(1.5*q**4-9*q**2)
def bounce(k,eta,X,N,guess):
    t=(np.arange(N)+0.5)*X/(2*N); w=2*np.pi*np.arange(N)/X; C=np.cos(np.outer(t,w)); wt=np.full(N,2.0/N); wt[0]=1.0/N
    a=wt*(C.T@guess(t)); lam=w*w+eta*w
    for it in range(200):
        q=C@a; r=lam*a+wt*(C.T@F(k,q)); e=1e-6; dF=(F(k,q+e)-F(k,q-e))/(2*e)
        J=np.diag(lam)+(wt[:,None]*C.T)@(dF[:,None]*C); d=np.linalg.solve(J,r); s=min(1,0.25/max(abs(C@d).max(),1e-99)); a=a-s*d
        if abs(d).max()<1e-12: break
    n2=X/2*np.r_[2.0,np.ones(N-1)]              # int over the box of cos^2
    q=C@a; return 0.5*np.sum(lam*a*a*n2)+2*np.sum(V(k,q))*X/(2*N),a.sum(),abs(r).max(),(lambda s:np.cos(np.outer(np.minimum(s,X/2),w))@a)
bad=0
one={}
import re,sys
for line in open(sys.argv[1]) if len(sys.argv)>1 else []:
    if line.startswith(('test','cubic')): cur=line.split(':')[0]
    m=re.match(r'\s*([\d.]+) S=([\d.]+)',line)
    if m: one[cur,float(m[1])]=float(m[2])
for k in ('test','cubic'):
    s=6.0 if k=='test' else 1.0; T=lambda e:1+(3 if k=='test' else 1)*e/s; N1=600 if k=='test' else 300; prev=lambda t:1.05/np.cosh(np.minimum(s**0.5*t/2,300))**2; last=0.0
    for eta in (0.1,0.5,1.0,1.5,2.2,3.2,5.0,7.0,10.0,14.0,20.0):
        f=T(last)/T(eta); g=lambda t,pr=prev,f=f:pr(t*f); out=[]
        for X in (60*T(eta),120*T(eta)):
            r=bounce(k,eta,X,int(X/(60*T(eta))*N1),g); assert r[2]<1e-8 and 0.9<r[1]<1.9,(k,eta,r[:3]); out.append(r)
        prev=out[0][3]; last=eta
        if eta not in (0.1,1.0,5.0,10.0,20.0): continue
        S=(4*out[1][0]-out[0][0])/3; ref=one.get((k,eta)); d=abs(S-ref) if ref else float('nan'); bad+=not(d<2e-5*S)
        print("%5s eta=%5.1f box: S=%.6f, %.6f; extrapolated S=%.6f q(0)=%.4f; difference to method 1: %.1e"%(k,eta,out[0][0],out[1][0],S,out[1][1],d))
print("RESULT bounce_2 bad =",bad)
