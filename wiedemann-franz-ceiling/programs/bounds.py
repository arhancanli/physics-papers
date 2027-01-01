# Numbers used in the proofs (units k = hbar = T = 1, W = phonon energy / kT).  Part A: rational arithmetic only, one-sided at every step.  Part B: floating point.
import math,sys,resource
from fractions import Fraction as Q
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq,minimize_scalar
bad=0
def ok(name,cond,text="",fail=False):
    global bad; good=(not cond) if fail else cond; bad+=not good
    print(("ok " if good else "BROKEN ")+name+(" (must fail)" if fail else "")+"  "+text)
# ---------- Part A
PL,PH=Q(314159265358979,10**14),Q(314159265358980,10**14)                 # pi between these
bL,bH=(PL**2-6)/(3*PL**2),(PH**2-6)/(3*PH**2)                            # b=(pi^2-6)/(3 pi^2) grows with pi
def expo(x,N=60):                                                        # lower and upper bound of e^x, 0<x<20
    t=s=Q(1)
    for k in range(1,N): t=t*x/k; s+=t
    return s,s+t*x/N/(1-x/N)
def sq(x,up):                                                            # square root, 15 digits, rounded down or up
    n=math.isqrt(int(x*10**30)); return Q(n+2 if up else n,10**15)
def N(W,b,up):                                                           # sinh W - W - b W (cosh W - 1); F(W)<1 iff >0
    l,u=expo(W); a=(u if up else l); i=1/(l if up else u); j=1/(u if up else l)
    return (a-j)/2-W-b*W*(((l if up else u)+(1/u if up else 1/l))/2-1)
ok("A1 signs of the series",1-7*bH>0 and 1-9*bL<0,"1-7b=%.4f  1-9b=%.4f"%(1-7*bH,1-9*bL))
ok("A2 W0 above 7.601",N(Q(7601,1000),bH,False)>0); ok("A3 W0 below 7.602",N(Q(7602,1000),bL,True)<0)
ok("A4 limit 7.65 instead of 7.601",N(Q(765,100),bL,True)>0,fail=True)
CL,CH=1/bH-1,1/bL-1; SL,SH=sq(CL**2-1,False),sq(CH**2-1,True); al=Q(25823,10000)
ok("A5 a=arccosh(1/b-1) above 2.5823",expo(al)[1]<=CL+SL)
def closed(a,S,b,P): return a*(3*a**6+21*P**2*a**4+49*P**4*a**2+31*P**6)/(21*S*b)
zu=sum(Q(1,n**7) for n in range(1,11))+Q(1,6*10**6)
lo=closed(al,SH,bH,PL); ok("A6 exponent 6: closed form above 10080 zeta(7)",lo>10080*zu,"%.2f > %.2f"%(lo,10080*zu))
# ---------- Part B
b=(math.pi**2-6)/(3*math.pi**2)
g=lambda W: W/(2*math.sinh(W/2)**2)
F=lambda W: W/math.sinh(W)*(1+b*(math.cosh(W)-1))
def h(W):                                                                # h = g/F - g
    if W<1e-3: return W*(1/3-b)
    return 1/math.tanh(W/2)/(1+b*(math.cosh(W)-1))-W/(2*math.sinh(W/2)**2)
G=lambda x,W: (1+math.cosh(x))/(math.cosh(x)+math.cosh(W))/math.tanh(W/2); w=lambda x:.25/math.cosh(x/2)**2
e=max(abs(3/math.pi**2*g(W)*2*quad(lambda x:w(x)*x*x/G(x,W),0,60,epsabs=1e-13,limit=200)[0]/F(W)-1) for W in (.3,1,3,7.6,12)); ok("B1 formula for F by quadrature",e<1e-9,"largest difference %.1e"%e)
e=max(abs(2*quad(lambda x:w(x)*G(x,W),0,60,epsabs=1e-13,limit=200)[0]/g(W)-1) for W in (.3,1,3,7.6,12)); ok("B2 thermal mean rate g(W)",e<1e-9,"%.1e"%e)
W0=brentq(lambda W:F(W)-1,5,9,xtol=1e-12); print("W0 = %.5f"%W0)
I=lambda p,hi=90: quad(lambda W:W**p*h(W),0,min(hi,W0),epsabs=1e-12,limit=200)[0]+(quad(lambda W:W**p*h(W),W0,hi,epsabs=1e-12,limit=200)[0] if hi>W0 else 0)
v=quad(lambda W:W**6/(1+b*(math.cosh(W)-1)),0,90,limit=300)[0]; ok("B3 closed form of the integral by quadrature",abs(v/float(closed(Q(math.acosh(1/b-1)),Q(math.sqrt((1/b-1)**2-1)),Q(b),Q(math.pi)))-1)<1e-9,"%.3f"%v)
print("integral of W^p h over all W / over W<W0:  "+"  ".join("p=%d: %.3f"%(p,I(p)/I(p,W0)) for p in range(0,8)))
ok("B4 exponent 6",I(6)>0); ok("B5 exponent 7",I(7)>0,fail=True); print("largest exponent %.3f"%brentq(I,6,7,xtol=1e-6))
r=minimize_scalar(h,bounds=(W0,14),method="bounded"); mn=min(h(W) for W in np.linspace(1,5,2001)); mn4=min(h(W) for W in np.linspace(1,4,2001))
print("largest deficit %.3e at W = %.2f; least h on 1..5: %.4f, on 1..4: %.4f; needed share %.2f and %.2f per cent"%(-r.fun,r.x,mn,mn4,-100*r.fun/mn,-100*r.fun/mn4))
print("h(W): "+"  ".join("%g:%.5f"%(W,h(W)) for W in (.5,1,2,3,4,5,6,7,8,9,10,12)))
# acoustic part ~ w^n up to w1 (weight 1 in int S dw/w) plus one sharp line at rho*w1 of weight s: largest s allowed at every temperature
print("largest allowed weight of a line above an acoustic part S ~ w^n, in units of the acoustic weight (least over all temperatures)")
Ws=np.linspace(1e-6,70,70001); hv=np.array([h(x) for x in Ws])
worst=9e9
for n in (2,4,6):
    c=np.concatenate([[0],np.cumsum((Ws[1:]**n*hv[1:]+Ws[:-1]**n*hv[:-1])/2*(Ws[1]-Ws[0]))]); out=[]
    for rho in (1,1.2,1.5,2,3,5,10):
        m=1e99
        for i in range(500,70001,10):
            x=rho*Ws[i]
            if W0<x<300: m=min(m,n*c[i]/Ws[i]**n/(x*-h(x)))
        out.append("%g: %.3g"%(rho,m)); worst=min(worst,m if n<6 else worst)
    print(" n=%d  rho "%n+"  ".join(out))
ok("B6 a line of ten times the acoustic weight is allowed for n=2 and 4",worst>10,"least value %.3g"%worst)
for m,t in (("Al",9.9),("V",8.2),("Nb",6.5),("Ta",5.1)): print("%s: computed spectrum ends near %.1f THz (read off a published figure) = %.0f K, divided by W0: %.1f K"%(m,t,47.9924*t,47.9924*t/W0))
# polar coupling with static screening, squared coupling q^2/(q^2+K^2)^2 on a sphere, y=q^2/k_F^2, k=K^2/k_F^2: mean cosine
mc=lambda k: quad(lambda y:(1-y/2)*y/(y+k)**2,0,4)[0]/quad(lambda y:y/(y+k)**2,0,4)[0]; k0=brentq(mc,.1,9); rs=k0*math.pi*(9*math.pi/4)**(1/3)/4
ok("B7 screened polar coupling: mean cosine above -1/3, zero near K=1.07 k_F",abs(math.sqrt(k0)-1.073)<1e-3 and min(mc(k) for k in np.logspace(-3,4,60))>-1/3,"K/k_F = %.4f, Thomas-Fermi r_s = %.3f"%(math.sqrt(k0),rs))
ok("B8 mean cosine not negative at K=2 k_F",mc(4.)>=0,"%.3f"%mc(4.),fail=True)
print("free electrons, one per atom: Debye wave number %.4f k_F, cosine there %.4f; corner of the bcc zone %.4f k_F"%(2**(1/3),1-2**(2/3)/2,2*math.pi/(6*math.pi**2)**(1/3)))
print("peak MB %d"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print("RESULT ALL PASSED" if not bad else "RESULT %d BROKEN"%bad); sys.exit(bad>0)
