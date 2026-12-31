# The universal curve h(t) by two formulas, the chord table, the weaker curve k(t), the curve with repulsion, the curvature near T_c.
import numpy as np, mpmath as mp, json, os
from scipy.special import digamma, zeta
from scipy.optimize import brentq
C7=7*zeta(3); ge=np.euler_gamma; mp.mp.dps=20
g=lambda u: digamma(.5+1j*np.sqrt(u)).real-digamma(.5)
# Gaussian average of g by quadrature; the substitution z = y^3 removes the weak singularity at z = 0
y,q=np.polynomial.legendre.leggauss(400); y=(y+1)*.5*9**(1/3); q=q*.5*9**(1/3)*3*y*y*2*np.exp(-y**6/2)/np.sqrt(2*np.pi); Z2=y**6
Ga=lambda w: float(q@g(w*Z2))
def Gb(w):                                                             # G(w) = int_0^inf (1-exp(-w s^2/2))/(2 sinh(s/2)) ds
    r=1/(1+mp.sqrt(w)); return mp.quad(lambda s:(1-mp.exp(-w*s*s/2))/(2*mp.sinh(s/2)),[0,r/2,3*r,1+3*r,6,20,90])
def inv(f,x): return np.exp(brentq(lambda l:float(f(np.exp(l)))-x,-14,40 if f is g else 32,xtol=1e-13))
h=lambda t,f=Ga: C7*np.exp(-ge)/8 if t==0 else C7*t*t*inv(f,-np.log(t))
k=lambda t: C7*np.exp(-2*ge)/16 if t==0 else C7*t*t*inv(g,-np.log(t))
if __name__=='__main__':
    print('h(0) = %.6f   k(0) = R0 = %.6f   sqrt(2 R0) = %.6f'%(h(0),k(0),np.sqrt(2*k(0))))
    T=[0,.05,.1,.2,.3,.4,.5,.6,.7,.8,.9,.95]; a=[h(t) for t in T]; b=[h(0)]+[float(C7*t*t*np.exp(float(mp.findroot(lambda l:Gb(mp.exp(l))+mp.log(t),(np.log(h(t)/(C7*t*t))+.01,np.log(h(t)/(C7*t*t))-.01),solver='secant',tol=1e-12)))) for t in T[1:]]
    print('t     '+' '.join('%6.2f'%t for t in T)); print('h     '+' '.join('%6.4f'%x for x in a)); print('k     '+' '.join('%6.4f'%k(t) for t in T)); print('largest difference of the two formulas for h: %.1e'%max(abs(np.array(a)-b)))
    for t1 in (.8,.9,.95): print('chord t1=%.2f '%t1+' '.join('%6.4f'%(h(t)*(1-t1)/h(t1)) for t in T if t<t1))
    # log-concavity of w G'(w) in ln w, used for the chord statement and proved in the paper
    s=np.linspace(-12,25,741)
    G=np.array([Ga(np.exp(x)) for x in s]); d=np.log(np.diff(G)); print('largest second difference of ln(dG/dln w): %.1e (must not be positive beyond rounding)'%np.diff(d,2).max())
    # repulsion of strength m in every channel orthogonal to the gap function: E[1/(m+1/S)] = 1/(lam+m) at T = 0
    print('floor at T=0 with repulsion m in all other channels (columns m = 0 .05 .1 .3 1 infinite; last: Tc/cut-off)')
    M=[0,.05,.1,.3,1.,1e9]; rep={}
    for lam in (.1,.15,.2,.25,.3):
        row=[]
        N=lambda x: digamma(x+.5)-digamma(.5)-1/lam; x=brentq(N,.05,1e6); tc=1/(2*np.pi*x)       # sum_{n<N} 1/(n+1/2) = 1/lam, cut-off energy 1
        for m in M:
            f=lambda l: float(q@(1/(m+1/(.5*np.log1p(4/(np.exp(l)*Z2))))))/(q.sum())-1/(lam+m)
            if m>1e6: f=lambda l: lam-float(q@(1/(.5*np.log1p(4/(np.exp(l)*Z2)))))
            s2=np.exp(brentq(f,-60,5,xtol=1e-12))                       # variance of v.P in units of the cut-off
            row.append(C7*s2/(4*np.pi*tc)**2)                           # H/(T_c|H'|) = 7 zeta(3) s2/(4 pi T_c)^2
        rep[lam]=row; print('lam=%.2f  '%lam+' '.join('%6.4f'%z for z in row)+'   Tc/cut-off %.5f'%tc+'   second order, m=.1: %.4f'%(h(0)*np.exp(-np.pi**2/4*lam*.1/(lam+.1))))
    c=93*zeta(5)/C7**2; print('curvature near T_c: chord slope/true slope = 1 + (%.4f m2 - 1.5)(1-t); bends upward if m2 > %.4f'%(c,1.5/c))
    for p,r in ((0,1),(.5,2),(.5,5),(.5,10),(.9,10)):
        wb=p/r**2+1-p; m2=(p/r**4+1-p)/wb**2; W=lambda H:p*Ga(H/r**2)+(1-p)*Ga(H); o=[C7*wb*t*t/(1-t)*np.exp(brentq(lambda l:W(np.exp(l))+np.log(t),-14,20,xtol=1e-13)) for t in (.99,.97,.95,.9,.8)]
        print('two cylinders, share of the slow one %.1f, speeds 1:%d, m2=%.2f, chord/true slope at t=.99 .97 .95 .9 .8: '%(p,r,m2)+' '.join('%.3f'%x for x in o)+'  | 5 per cent reached at 1-t = %.3f (first order)'%(.05/abs(c*m2-1.5)))
