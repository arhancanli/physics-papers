# Drift inequality of Section 3 for the function G = sum chi(x_i) - C phi(sigma), sigma^-2 = sum x_i^-2, constants chosen in the order of the proof, isotropic recoil (4a > 4/3).
# L G computed exactly for chi (closed form in x^2 where chi = x^2 - m/2) and by Gauss quadrature on the sphere for phi(sigma), high precision.
import random
from mpmath import mp, mpf, log, exp, sqrt, cos, sin, pi
from numpy.polynomial.legendre import leggauss
def run(a,b,d,n,seed=3):
    mp.dps=60;a=mpf(a);b=mpf(b);tau=mpf(1)/3;c0=a*a+b*b;e=mpf(1)/3
    be=lambda e:4*a*(1-e)-(1+tau)*(1+e)**3
    while be(e)<=0:e*=mpf('.9')
    e/=2;beta=be(e);C=8*a*d*d/beta;kap=tau/(32*C*d)
    R=lambda x:1/((x+a)**2+b*b)+1/((x-a)**2+b*b)
    def ok(x):
        q=((x+a)**2+b*b)*((x-a)**2+b*b);return abs(x*x*(x*x+c0)/q-1)<=e and abs(x**4/q-1)<=e
    X=2*(a+b)
    while not all(ok(X*mpf(1.05)**j) for j in range(200)):X*=mpf('1.1')
    ell=max(X+2,60/e)                       # "l large": 60/e makes the gradient of sigma vary by a factor < sqrt(1+e) over a jump
    mp.dps=int(2.6*float(1/kap+log(ell))/2.302585)+60;tau=mpf(1)/3;kap=tau/(32*C*d)
    lp=ell*exp(1/kap);m=33*a*(d*(lp+2)**2+c0)/tau*mpf('1.01')
    F=lambda y:kap*(y*y*log(y/ell)-y*y/2+ell*ell/2);Flp=F(lp)
    phi=lambda x:mpf(0) if x<=ell else (F(x) if x<=lp else Flp+x*x-lp**2)
    sig=lambda p:mpf(0) if any(x==0 for x in p) else 1/sqrt(sum(1/x**2 for x in p))
    gx,gw=leggauss(4);na=8;sph=[(mpf(float(u)),mpf(float(w))/2/na,2*pi*(k+mpf(1)/2)/na) for u,w in zip(gx,gw) for k in range(na)]
    sw=sum(w for _,w,_ in sph);pts=[((sqrt(1-u*u)*cos(t),sqrt(1-u*u)*sin(t),u),w/sw) for u,w,t in sph]
    rnd=random.Random(seed);bad=0;cnt=[0,0];worst=None
    for _ in range(n):
        mode=rnd.random()
        if mode<.5: s0=(ell-2)*exp(mpf(rnd.random())*log((lp+2)/(ell-2)));  # zone II
        else: s0=(lp+2)*exp(mpf(rnd.random())*8)
        y=[mpf(1)]+[mpf(1)+mpf(rnd.choice([0,.01,.3,3,1e3]))*mpf(rnd.random()) for _ in range(d-1)]
        p=[s0*u for u in y];
        if mode<.5: p[-1]=sqrt(2*m)*exp(mpf(rnd.random())*3*rnd.choice([0,1]))
        s=sig(p)
        if not(s>=ell-2):continue
        z=min(p);zone=0 if s<lp+2 else 1
        chi=mpf(0)
        for i,x in enumerate(p):
            if x*x>m: # X'(u)<=1: worst case of the convex function is X' * L(x^2)
                t=(1+tau)*R(x)+2*x*(1/((x+a)**2+b*b)-1/((x-a)**2+b*b))+tau*sum(R(y2) for j,y2 in enumerate(p) if j!=i)
                chi+=t if x*x>=2*m else min(t,0)
        ph0=phi(s);lph=mpf(0)
        for i in range(d):
            for sg in(1,-1):
                r=1/((sg*p[i]+a)**2+b*b)
                for k,w in pts:
                    q=[p[j]-k[j]+(sg if j==i else 0) for j in range(d)];lph+=r*w*(phi(sig(q))-ph0)
        tot=chi-C*lph;cnt[zone]+=1;rel=tot/R(z)
        if tot<=0:bad+=1
        if worst is None or rel<worst[0]:worst=(rel,zone+2)
    print(f"a={mp.nstr(a,4)} b={mp.nstr(b,4)} d={d} beta={mp.nstr(beta,3)} C={mp.nstr(C,4)} l={mp.nstr(ell,4)} log l'={mp.nstr(log(lp),5)} zones II,III={cnt} bad={bad} min LG/R={mp.nstr(worst[0],4)} in zone {worst[1]}",flush=True);return bad
b=0
for a_,b_,d,n in((2.5,1,2,60),(2.5,1,3,25),(5.5,5,3,25),(50.5,50,2,60),(1,.1,2,25)):b+=run(a_,b_,d,n)
print("RESULT bad =",b)
