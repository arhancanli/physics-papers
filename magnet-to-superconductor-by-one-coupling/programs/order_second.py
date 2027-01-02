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
M=3000; edge=[-1+2*k/M for k in range(M+1)]; cdf=[1-math.acos(max(-1.,min(1.,t)))/math.pi for t in edge]
pr=np.array([cdf[k+1]-cdf[k] for k in range(M)])                       # mass of bin k, moved to its upper edge edge[k+1]
p2=np.convolve(pr,pr); p3=np.convolve(p2,pr)                            # index sum j: S=-3+2(j+3)/M
j=np.arange(len(p3)); S=-3+2*(j+3)/M; E=3-S; eps=.01; ok=E>eps-1e-12; w=p3[ok]; s=S[ok]; e=E[ok]; P=np.maximum(s,0)/3
k=(math.pi/6)*2**-1.5; tail1=k*1.5*(eps+6/M); tail3=k*3*math.sqrt(eps+6/M)   # rounding moves S up by at most 6/M
I=[(w*P/np.sqrt(e)).sum()+tail1,(w*s*P/np.sqrt(e)).sum()+3*tail1,(w*P/e).sum()+tail3]; I=[x*(1+1e-9) for x in I]
print("total mass %.12f ; upper bounds I1 %.5f I2 %.5f I3 %.5f"%(p3.sum(),*I))
up=[F(math.ceil(x*10**5),10**5) for x in I]                               # from here on rational arithmetic
def sq(x):                                                                # rational upper bound of a square root
    r=F(math.isqrt(int(x*10**24))+1,10**12); assert r*r>=x; return r
def order(B,T,ln): tau=1-T*ln/3; return tau/5-F(1,2)*sq(up[0]*(up[0]*12*tau/5+B*up[1]))-T*up[2]/2
L16,L6=F(2772589,10**6),F(1791760,10**6)                                  # upper bounds of ln 16, ln 6
for nm,B in(("magnet",F(8,9)),("pairs",F(5,4))):
    t=[max(F(n,1000) for n in range(0,400) if n==0 or order(B,F(n,1000),l)>0) for l in(L16,L6)]
    lim={"magnet":(.0365,F(136,1000)),"pairs":(.0238,F(87,1000))}[nm]; check(nm+", every ratio of the couplings",order(B,F(0),L16)>=lim[0] and t[0]>=lim[1],"order at T = 0 at least %.5f, positive up to T/V = %.3f"%(float(order(B,F(0),L16))-5e-6,float(t[0])))
check("control: cap 5/2 must give nothing",order(F(5,2),F(0),L16)<0)
end()
