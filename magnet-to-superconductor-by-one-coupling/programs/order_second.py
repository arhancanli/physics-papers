# Second method for the integrals: S is a sum of three independent variables cos p; each is rounded up to a grid and the
# probabilities are convolved; the part E < eps by a bound on its volume. Double precision with a margin of 1e-9, the last step in rational numbers.
import math
from fractions import Fraction as F
import numpy as np
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
M=9000; edge=[-1+2*k/M for k in range(M+1)]; cdf=[1-math.acos(max(-1.,min(1.,t)))/math.pi for t in edge]
pr=np.array([cdf[k+1]-cdf[k] for k in range(M)])                       # mass of bin k, moved to its upper edge edge[k+1]
p2=np.convolve(pr,pr); p3=np.convolve(p2,pr)                            # index sum j: S=-3+2(j+3)/M
j=np.arange(len(p3)); S=-3+2*(j+3)/M; E=3-S; eps=.002; ok=E>eps-1e-12; w=p3[ok]; s=S[ok]; e=E[ok]; P=np.maximum(s,0)/3
e1=eps+6/M; k=(2/(1-math.pi**2*e1/24))**1.5/(6*math.pi**2);   # E >= 2p^2/pi^2, hence p^2 <= pi^2 e1/2 and E >= (p^2/2)(1-p^2/12) in the tail E <= e1
tail1=k*1.5*e1; tail3=k*3*math.sqrt(e1)   # rounding moves S up by at most 6/M
I=[(w*P*np.sqrt((3+s)/e)).sum()+math.sqrt(6)*tail1,(w*P/e).sum()+tail3]; I=[x*(1+1e-9) for x in I]
print("total mass %.12f ; upper bounds I %.5f J %.5f"%(p3.sum(),*I))
up=[F(math.ceil(x*10**5),10**5) for x in I]                               # from here on rational arithmetic
def sq(x):                                                                # rational upper bound of a square root
    r=F(math.isqrt(int(x*10**24))+1,10**12); assert r*r>=x; return r
L16=F(2772589,10**6)                                                      # upper bound of ln 16
def order(T,y=5): tau=1-T*L16/3; return tau/y-sq(F(y-1,y)*tau)*up[0]/2-T*up[1]/2
t=max(F(n,1000) for n in range(400) if order(F(n,1000))>0)
check("formula (3), both kinds, every ratio",order(F(0))>=F(42,1000) and t>=F(19,100),"order at T = 0 at least %.5f, positive up to T/V = %.3f"%(float(order(F(0))),float(t)))
check("control: seven components must give nothing",order(F(0),7)<0)
end()
