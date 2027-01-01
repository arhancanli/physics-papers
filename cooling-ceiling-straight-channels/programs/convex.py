# Bound for CONVEX passages. In units t = sqrt(lambda) U/U0 the resolvent bound is (nu/sqrt z) * j(tm), tm = value at the fastest point,
# j(tm) = min over p (p(0)=1) of int_0^tm max_A A(t) [p'^2 + (t p^2)'] dt, where the share A(t) of the open area with velocity above t obeys
# (1-sqrt(t/tm))^2 <= A(t) <= sqrt(1-t/tm)  (Makar-Limanov + Brunn-Minkowski; Payne).  Every p gives a valid bound.
import numpy as np, resource
from scipy.optimize import minimize, brentq
z=brentq(lambda t:np.exp(t)-1-2*t,1,2); C=2*(1-np.exp(-z))/np.sqrt(z)
M=24; xs=(np.linspace(0,1,M+1))**1.0; Q=6
gx=np.concatenate([xs[i]+(xs[i+1]-xs[i])*(np.arange(Q)+.5)/Q for i in range(M)]); gw=np.repeat(np.diff(xs)/Q,Q); ix=np.repeat(np.arange(M),Q)
Up=np.sqrt(1-gx); Lo=(1-np.sqrt(gx))**2; fr=(gx-xs[ix])/(xs[ix+1]-xs[ix]); hx=np.diff(xs)[ix]
def J(q,tm,lower=True):
    p=np.concatenate([[1],q]); d=(p[ix+1]-p[ix])/hx/tm; v=p[ix]+fr*(p[ix+1]-p[ix]); t=gx*tm
    B=d*d+v*v+2*t*v*d; A=np.where(B>0,Up,Lo if lower else 0)
    g=A*B*gw*tm; r=g.sum(); dB_d=2*d+2*t*v; dB_v=2*v+2*t*d; G=np.zeros(M+1); w=A*gw*tm
    np.add.at(G,ix+1,w*(dB_d/hx/tm+dB_v*fr)); np.add.at(G,ix,w*(-dB_d/hx/tm+dB_v*(1-fr))); return r,G[1:]
def slotj(tm,n=400):                                  # exact resolvent value of the slot itself, for comparison
    y=(np.arange(n)+.5)/n; h=1/n; U=tm*(1-y*y); a2=2*tm; a=np.sqrt(a2)   # half-width a with G=1: tm = a^2/2
    K=np.zeros((3,n)); g=1/h; K[1]=2*g; K[1,0]=g; K[1,-1]=3*g; K[0,1:]=-g;K[2,:-1]=-g
    from scipy.linalg import solve_banded
    m=U*h*a*a; K[1]+=m; b=np.zeros(n); b[-1]=2*g; P=solve_banded((1,1),K,b); return (m*P).sum()/a/a
best=0; q=1-.5*xs[1:]
def grid(tm):
    global xs,gx,gw,Up,Lo,fr,hx
    xs=np.linspace(0,1,M+1)**(1 if tm<=8 else 3); gx=np.concatenate([xs[i]+(xs[i+1]-xs[i])*(np.arange(Q)+.5)/Q for i in range(M)]); gw=np.repeat(np.diff(xs)/Q,Q)
    Up=np.sqrt(1-gx); Lo=(1-np.sqrt(gx))**2; fr=(gx-xs[ix])/(xs[ix+1]-xs[ix]); hx=np.diff(xs)[ix]
for tm in np.concatenate([np.linspace(.3,3,28),[3.5,4,5,6,8,10,15,20,30,50,100,1000]]):
    grid(tm); c=[]
    for s in (q,1-.5*np.minimum(1,xs[1:]*tm),np.where(xs[1:]*tm<1,1-.5*xs[1:]*tm,.5/np.maximum(xs[1:]*tm,1))):
        r=minimize(J,s,args=(tm,),jac=True,method='L-BFGS-B',options=dict(maxiter=600)); c.append((r.fun,tuple(r.x)))
    v,q=min(c); q=np.array(q); best=max(best,v); print("tm %.3g j %.4f bound %.4f | slot %.4f"%(tm,v,C*v,C*slotj(tm)))
print("CONVEX PASSAGES: constant <= %.4f  (general .6382, slot itself .5273)"%(C*best))
# pipe must lie below; control: an illegal area share A=1 must push the bound above
grid(1.); Up[:]=1; r=max(min(minimize(J,s,args=(tm,),jac=True,method='L-BFGS-B').fun for s in (1-.5*xs[1:]*min(tm,1),1-.5*xs[1:])) for tm in (1.,1.2))
print("CONTROL area share 1 (thin-wire case): %.4f must be near .6382, not below the convex bound: %s"%(C*r,"ok" if C*r>.63 else "FAILED"))
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
