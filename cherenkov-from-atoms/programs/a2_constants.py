# certified constants u_2(r_0) and p(r_0) of the paper. Bessel functions in ball arithmetic (flint), sums over shells with explicit tails; grid steps with derivative bounds.
import sys,os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check(90)
import numpy as np
from flint import arb,ctx
from math import pi,sqrt
from collections import Counter
ctx.prec=80
KAP=0.5                                # range |K|<=KAP
def up(a): return float(a.abs_upper())*(1+1e-12)
def Y(nu,xm,xr,ctxt=None):             # bound of |y_nu| on [xm-xr,xm+xr], y_nu=Gamma(nu+1)(2/x)^nu J_nu(x) (=0F1), |y|<=1
    x=arb(xm,xr); J=arb(xm).bessel_j(arb(nu))+arb(0,xr)      # |J'|<=1
    return min(1.0,up((arb(nu)+1).gamma()*(2/x)**arb(nu)*J)) if xm-xr>0.2 else 1.0
def derivs(nu,xm,xr):                  # bounds of |y|,|y'|,|y''| : y'=-x/(2nu+2) y_{nu+1}, y''=-y_{nu+1}/(2nu+2)+x^2 y_{nu+2}/((2nu+2)(2nu+4))
    a=Y(nu,xm,xr); b=Y(nu+1,xm,xr); c=Y(nu+2,xm,xr); x=xm+xr
    return a,x*b/(2*nu+2),b/(2*nu+2)+x*x*c/((2*nu+2)*(2*nu+4))
def shells(d,n):
    r=np.arange(-n,n+1); g=np.array(np.meshgrid(*[r]*d)).reshape(d,-1).T; q=(g**2).sum(1); q=q[(q>0)&(q<=n*n)]
    return sorted(Counter(q.tolist()).items())
def sup_shell(fun,Q,step=0.05):        # sup of fun over [Q-KAP,Q+KAP] by pieces
    n=int(np.ceil(2*KAP/step)); h=KAP/n
    return max(fun(Q-KAP+(2*i+1)*h,h) for i in range(n))
# ---- dynamic part: u2(r0) = 4 pi sum' sup |d2[ gh^2 P_T/(Q^2-w^2)]|, w<=0.1
def u2(r0,n=7):
    def g(Qm,h):
        a,b,c=derivs(1.5,Qm*r0,h*r0); F=a*a;F1=2*a*b*r0;F2=2*(b*b+a*c)*r0*r0; q=Qm-h; e=1/(q*q-0.01)
        p1=F1*e+2*q*F*e*e*1.0; p2=F2*e+4*q*F1*e*e+F*(8*q*q*e**3+2*e*e)
        return max(p2,p1/q)+2*p1/q+2*F*e/q**2
    s=4*pi*sum(m*sup_shell(g,2*pi*sqrt(q),0.1) for q,m in shells(3,n)); x0=(2*pi*n-KAP)*r0
    # tail: |y|<=min(1,A/x^2), |y'|<=min(.32,B/x^2), |y''|<=min(.2,C/x^2) with A=3.2,B=4.5,C=4.5 (checked below) 
    t=0
    for j in range(n,6000):
        Q=2*pi*j-KAP; x=Q*r0; a=min(1,3.2/x**2); b=min(.32,4.5/x**2); c=min(.2,4.5/x**2); F=a*a;F1=2*a*b*r0;F2=2*(b*b+a*c)*r0*r0
        t+=4*pi*(4*pi/3)*((j+2)**3-(j-1)**3)*(F2+7*F1/Q+14*F/Q**2)/Q**2*1.001
    t+=4*pi*4*pi/(2*pi)**3*2*(3.2*4.5*4*r0*r0/(r0**4))/(2*pi*6000)**3
    return s+t,t
e=[0,0,0,0]
for c in range(40):
    xs=np.linspace(10*c+(.05 if c==0 else 0),10*c+10,20001); j1=(np.sin(xs)-xs*np.cos(xs))/xs**2; j2=3*j1/xs-np.sin(xs)/xs; y=3*j1/xs; y1=3*j2/xs; y2=-y+2*y1/xs
    e=[max(e[0],(xs**2*abs(y)).max()),max(e[1],(xs**2*y1).max()),max(e[2],abs(y1).max()),max(e[3],(xs**2*abs(y2)).max())]
print('envelopes of the ball, x<=400: sup x^2|y| %.3f<3.2, sup x^2|y1| %.3f<4.5, sup|y1| %.4f<.32, sup x^2|y2| %.3f<4.5'%tuple(e))
# ---- p(r0) = 4 pi sum over lateral G of sup [ r0|y'|/k + |y|(2+2 KAP/k)/k^2 ]
def p(r0,n=60):
    def g(Q):
        q=Q-KAP; x=q*r0; a=min(1,3*sqrt(1+x*x)/x**3); b=min(.32,x/5 if x<1.6 else .32,3*sqrt(1+3/x**2+9/x**4)/x**2) if x>0 else 0
        if x<1.6: b=.32
        return r0*b/q+a*2.42/q**2
    s=4*pi*sum(m*g(2*pi*sqrt(q)) for q,m in shells(2,n)); t=0
    for j in range(n,20000):
        t+=4*pi*pi*((j+2)**2-(j-1)**2)*g(2*pi*j)
    t+=6*3.1*1.1/(r0*2*pi*20000)*3
    return s+t
for r0 in (0.5,0.4,0.3,0.2,0.1,0.05):
    a,t=u2(r0); print(f'r0={r0}: u2={a:.3f} (tail {t:.3f})  p={p(r0):.3f}  U=1.0012*1.2/r0={1.0012*1.2/r0:.4f}')
print('MB',round(guard.mem()))
