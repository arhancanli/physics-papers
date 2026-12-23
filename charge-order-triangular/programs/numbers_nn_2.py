# Numbers of Table 1, program 2: floating point, scan of the end inequality on a fine grid instead of iteration.
import math
K=10.9071429; al0=4.83; Z=1/11
def sup(x,tau,cw,g):
    den=.25-cw-K*x-(al0+math.log(g)/6)*tau if tau else .25-cw-K*x
    if den<=0: return None
    best=0
    for k in range(1,400001):
        e=k*1e-5
        f=math.sqrt(24*e)-2*e if e<=1.5 else 3
        P=e/6; h=P*math.log(Z/P) if P<Z/math.e else Z/math.e
        if den*e<=x*f+tau*h: best=e
    return best
F=lambda e:"%.4f"%(.375*e) if e is not None else "none"
for x in (.005,.01,.015,1/55): print("RESULT GS t/V=%.5f eps=%s"%(x,F(sup(x,0,0,1))))
for x,T in ((.005,.02),(.01,.01),(.01,.015),(.001,.04)): print("RESULT T>0 t/V=%s T/V=%s eps=%s %s"%(x,T,F(sup(x,T,0,1)),F(sup(x,T,0,2))))
