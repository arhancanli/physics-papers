"""Weak coupling: gap equation for a uniform and a d-wave gap; uniform gap with spin-orbit scattering (Abrikosov and Gor'kov): K = 1 - pi T sum D^2/[(w^2+D^2)(sqrt(w^2+D^2)+b)], entropy unchanged."""
import numpy as np
from numpy import pi
from scipy.optimize import brentq
from window import ys,Yinv
n=np.arange(20000)+.5; ph=(np.arange(64)+.5)*pi/128; c=np.cos(2*ph)**2
def gap(t,d=False):
    g=(lambda q: np.mean([2*a*(1/n-1/np.sqrt(n*n+q*q*a)).sum() for a in c])) if d else (lambda q:(1/n-1/np.sqrt(n*n+q*q)).sum())
    return 2*pi*brentq(lambda q: g(q)+np.log(t),1e-6,6/t,xtol=1e-9)   # D/T
def Kso(v,b): o=2*pi*n; e=np.sqrt(o*o+v); return 1-2*pi*(v/(e*e*(e+b))).sum()   # b in units of T
if __name__=='__main__':
    for t in (.3,.5,.7,.9):
        v=gap(t)**2; y,s=ys(v); b=brentq(lambda b:Kso(v,b)-s,0,50)*t; D=gap(t,True)**2; q=np.array([ys(D*a) for a in c]).mean(0)
        print("t %.1f uniform K %.3f S %.3f | K = S at b = %.3f T_c | K for b = .2, 1, 3 T_c: %.3f %.3f %.3f | d wave K %.3f S %.3f Y(S) %.3f"%((t,y,s,b)+tuple(Kso(v,a/t) for a in (.2,1,3))+(q[0],q[1],Yinv(q[1]))))
