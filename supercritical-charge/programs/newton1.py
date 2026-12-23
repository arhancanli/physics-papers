import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys; sys.path.insert(0,HERE)
from core1 import *
def root(Z,k,model,spec,lo=-6.0,exact=True):
    """approximate real root of Phi by bisection on E in (lo,-1) (thin balls, exact constants)"""
    f=lambda e: float(Phi(J(acb(e),1),arb(Z),k,model,spec,exact=exact)[0].real.mid())
    return f
def newton(Z,k,model,spec,E):
    for _ in range(40):
        P=Phi(J(acb(E),1),arb(Z),k,model,spec,exact=True); st=float((P[0].real/P[1].real).mid())
        E-=st
        if abs(st)<1e-13: break
    return E,P
def width(E,Z,k,P):
    z=zeta(arb(Z),True); g=(z*z-k*k).sqrt(); y=z*abs(arb(E))/(arb(E)**2-1).sqrt()
    T=(-2*arb.pi()*(y-g)).exp(); T2=(-2*arb.pi()*(y+g)).exp(); Q=-((1-T)/(1-T2)).log()/2
    return Q/P[1].real,T,P
def polec(E,Z,k,model,spec):
    """complex Newton on Phi - iQ"""
    z=zeta(arb(Z),True); g=acb((z*z-k*k).sqrt()); I=acb(0,1); E=acb(E)
    for _ in range(30):
        e=J(E,1); P=Phi(e,arb(Z),k,model,spec,exact=True)
        y=-e*acb(z)/(e*e-acb(1)).sqrt(); T=((y-g)*acb(-2*arb.pi())).exp(); T2=((y+g)*acb(-2*arb.pi())).exp()
        F=P+((acb(1)-T)/(acb(1)-T2)).log()*acb(0,1)/acb(2)
        d=F[0]/F[1]; E=(E-d).mid()
        if float(abs(d).mid())<1e-20: break
    return E
