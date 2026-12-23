"""Illustration in floating point, no part of a proof: Lemma 3.2 with the functions of the proof of Theorem A, tested straight from the
definition of the energy density at random (m, d1 m, d2 m), half of them close to the spiral; and the inequality |B| <= p sin(theta) on a grid."""
import numpy as np
from scipy.optimize import brentq
from scipy.integrate import cumulative_simpson
HC=np.pi**2/16; x,w=np.polynomial.legendre.leggauss(200); x=.5*np.pi*(x+1); w=w*.5*np.pi
esp=lambda h:0. if h>=HC else -brentq(lambda e:w@np.sqrt(2*h*(1-np.cos(x))+2*e)-np.pi,1e-300,.6,xtol=1e-15)
rng=np.random.default_rng(3); good=True; t=np.linspace(0,np.pi,20001); s=np.sin(t)
for h in (0.,.05,.1,.2,.3,.4,.5,.6,HC):
    c=esp(h); p=np.sqrt(2*h*(1-np.cos(t))-2*c); B=np.r_[0,cumulative_simpson(p-2*s*s,x=t)]; b=np.divide(B,s,out=np.ones_like(B),where=s>1e-6); g=b-np.cos(t); dg=np.gradient(g,t)
    slack=np.min((p*s-abs(B))[5:-5]/s[5:-5]); lam=-b/np.maximum(p,1e-12); lbar=.5*np.trapezoid(lam*s,t)
    M=200000; k=rng.integers(20,len(t)-20,M); th=t[k]; ph=rng.uniform(0,2*np.pi,M); C,Z,cp,sp=np.cos(th),np.sin(th),np.cos(ph),np.sin(ph); v=rng.normal(size=(4,M))*10**rng.uniform(-2,.7,M); n=M//2
    v[:,:n]*=1e-3; v[0,:n]-=(sp*p[k])[:n]*-1; v[2,:n]-=(cp*p[k])[:n]                                 # X = -p: d_t theta = p along t = (-sin psi, cos psi)
    v[0,:n]=-v[0,:n]; v[2,:n]=-v[2,:n]
    e1=np.stack([C*cp,C*sp,-Z]); e2=np.stack([-sp,cp,0*cp]); m=np.stack([Z*cp,Z*sp,C]); m1=v[0]*e1+v[1]*e2; m2=v[2]*e1+v[3]*e2
    eps=.5*(m1**2+m2**2).sum(0)+m[0]*m2[2]-m[1]*m1[2]+m[2]*(m1[1]-m2[0])+h*(1-C); gz=-dg[k]/Z; div=g[k]*(m1[1]-m2[0])+gz*(m1[2]*m[1]-m2[2]*m[0]); det=(m*np.cross(m1,m2,axis=0)).sum(0)
    r=eps+div-lam[k]*det-c; bad=eps+div+lam[k]*det-c; ok=slack>-1e-7 and r.min()>-1e-7 and (h==0 or bad.min()<-1e-3); good=good and ok
    print('h=%.4f e_sp=%.6f min(p-|B|/sin)=%.1e smallest value %.1e, near the spiral median %.1e; with the wrong sign of lambda %.1e; mean of lambda %.4f'%(h,c,slack,r.min(),np.median(r[:n]),bad.min(),lbar))
print('RESULT check_theorem_a','OK' if good else 'FAIL')
