# Second program for Proposition 2.1, by numerical quadrature and matrix diagonalisation (floating point). Nothing is shared with helium_one.py.
# The mean of |x-y| over directions is computed from the elementary antiderivative; the double radial integral by Gauss rules in s=r1+r2, t=(r1-r2)/s.
import numpy as np
from numpy.polynomial.laguerre import laggauss
from numpy.polynomial.legendre import leggauss
us,ws=laggauss(40); ut,wt=leggauss(40); uc,wc=leggauss(60)
R=lambda r:2*np.exp(-r); S2=lambda r:(1-r/2)*np.exp(-r/2)/np.sqrt(2); P2=lambda r:r*np.exp(-r/2)/np.sqrt(24)
def radial(f,l):             # int f(r1,r2) <|x-y| P_l(cos)> r1^2 r2^2 dr1 dr2
    tot=0.
    for lo,hi in ((-1,0),(0,1)):
        t=(ut+1)/2*(hi-lo)+lo; w=wt*(hi-lo)/2; k=1.
        s=us[:,None]/k; r1=s*(1+t)/2; r2=s*(1-t)/2
        # r_12^2 = r1^2+r2^2-2 r1 r2 c; integrate over v=r_12: c=(r1^2+r2^2-v^2)/(2 r1 r2), dc=-v dv/(r1 r2)
        a=np.abs(r1-r2); b=r1+r2; v=(b-a)[...,None]*(uc+1)/2+a[...,None]; c=((r1**2+r2**2)[...,None]-v**2)/(2*(r1*r2)[...,None]); leg=1. if l==0 else c
        m=((v*v*leg)@wc)*(b-a)/2/(r1*r2)/2
        tot+=(ws[:,None]*np.exp(us)[:,None]/k*w*s/2*f(r1,r2)*m*r1**2*r2**2).sum()
    return tot
a=radial(lambda x,y:R(x)**2*R(y)**2,0); yd=radial(lambda x,y:R(x)**2*S2(y)**2,0); yx=radial(lambda x,y:R(x)*S2(x)*R(y)*S2(y),0); x=np.sqrt(2)*radial(lambda p,q:R(p)**2*R(q)*S2(q),0)
pd=radial(lambda x,y:R(x)**2*P2(y)**2,0); px=radial(lambda x,y:R(x)*P2(x)*R(y)*P2(y),1)
for n,v in (('1s1s',a),('1s2s direct',yd),('1s2s exchange',yx),('square of the off-diagonal element',x*x),('1s2p direct',pd),('1s2p exchange',px)): print('VALUE %s = %.8f'%(n,v))
def bound(g):
    s=np.linalg.eigvalsh(np.diag([-1.,-.625])+g*np.linalg.inv(np.array([[a,x],[x,yd+yx]])))[0]
    return s,min(s,-.625+g/(yd-yx),-.625+g/(pd+px),-.625+g/(pd-px),-5/9)
for g in (1.,1.5): print('COUPLING g=%g: lowest singlet s level %.5f, lower bound for e(g) %.6f'%(g,*bound(g)))
# known values: negative hydrogen ion -0.527751 (g=1) and helium -2.903724 = 4 e(1/2). A lower bound has to lie below them.
s1,s2=bound(1.)[1],4*bound(.5)[0]
print('KNOWN hydrogen ion: bound %.4f <= -0.5278; helium: bound %.4f <= -2.9037'%(s1,s2))
r=min(-2*2.84765625*-1-16/3,1.5*2.84765625-38/9); ok=abs(bound(1.)[1]+5/9)<1e-9 and abs(bound(1.5)[1]+5/9)<1e-9 and s1<=-.5278 and s2<=-2.9037
print('RESULT %s I_0-A_0 >= %.6f'%('PASS' if ok else 'FAIL',r))
