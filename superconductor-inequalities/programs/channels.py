# Two bands (concentric cylinders, isotropic gaps): the slope when a second pairing channel is almost as strong; the chord test; the heat ratio with a repulsive channel.
import numpy as np, resource
from scipy.optimize import brentq
from curve import g, h, Ga, C7
E=np.eye(2)
def F(x,v2,W): return np.linalg.eigvalsh(W+np.diag([Ga(x*a/2) for a in v2]))[0]       # the lowest Landau level is exact here
def H(t,v2,W): return t*t*np.exp(brentq(lambda a:F(np.exp(a),v2,W)+np.log(t),-25,30,xtol=1e-12))
def model(a,d): f=np.array([np.cos(a),np.sin(a)]); return f,d*(E-np.outer(f,f))             # gap function f (times root of the weights), second eigenvalue of W = d
print('chord slope / true slope at t = .98 .95 .9; two equal shares, speeds 1:3, second eigenvalue d of W')
for d in (1e7,1.,.1,.02): f,W=model(np.pi/4,d); v2=[9.,1.]; s=1/(C7*(f*f@v2)/2); print('d=%-6g '%d+' '.join('%.3f'%(H(t,v2,W)/(1-t)/s) for t in (.98,.95,.9)))
rng=np.random.default_rng(5); lo=9; lin=9
for q in range(300):
    v2=np.exp(rng.normal(0,1.8,2)); f,W=model(rng.uniform(0,np.pi),np.exp(rng.uniform(-6,3))); a=rng.uniform(.4,.95); b=a*rng.uniform(.05,.95); lo=min(lo,H(b,v2,W)/H(a,v2,W)*h(a)/h(b))
print('chord test, 300 random two-band models: smallest ratio %.6f'%lo)
v2=[1.,1e4]; f,W=model(np.arccos(.2),.02); T=[.8,.85,.9]; y=[H(t,v2,W) for t in T]; c=np.polyfit(T,y,1); s=1/(C7*(f*f@v2)/2)
print('straight line through .8 .85 .9 T_c, speeds 1:100, share .04 slow, d=.02: H(0.02)/(T_c slope) with the fitted slope %.3f, with the true slope %.1f; line ends at %.3f T_c'%(-H(.02,v2,W)/c[0],H(.02,v2,W)/s,-c[1]/c[0]))
# heat ratio: W = -w0 on functions orthogonal to f (repulsive channel of strength m: w0 = 1/lam+1/m); solution of W D = -D ln(D/D0), E_c = N <D^2>/2
def R(p,f,w0):
    n=len(p); D=f*np.exp(-(p*f*f*np.log(abs(f))).sum())
    for i in range(80):
        r=-w0*(D-f*(p*f*D).sum())+D*np.log(abs(D)); J=-w0*(np.eye(n)-np.outer(f,p*f))+np.diag(np.log(abs(D))+1); s=np.linalg.solve(J,-r); D=D+s*min(1,.3*(abs(D)/(abs(s)+1e-300)).min())
        if abs(s).max()<1e-13: break
    return (p*D*D).sum()*(p*f**4).sum(),abs(r).max()
lo=9; n0=0
for q in range(3000):
    n=rng.integers(2,5); p=rng.dirichlet(np.ones(n)); f=np.exp(rng.normal(0,rng.uniform(.05,1.2),n))*rng.choice([-1,1],n); f/=np.sqrt((p*f*f).sum()); r,e=R(p,f,1/rng.uniform(.05,.3)+np.exp(rng.uniform(-4,3)))
    if e<1e-9: n0+=1; lo=min(lo,r)
print('heat ratio with repulsion, lambda .05 to .3: %d of 3000 models solved, smallest R/R0 %.7f'%(n0,lo))
print('peak %d MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1048576))
