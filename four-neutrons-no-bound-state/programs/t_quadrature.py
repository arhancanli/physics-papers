# Test: the quadratures behind D(0) and H(kappa^2) in both programs. Part 1: error of the composite Gauss rules for kappa^2 H(kappa^2)=kappa^2 int F(k)/(k^2+kappa^2) dk and for int F dk, F=g_t.g_u, UNIFORM in kappa (both programs).  Gauss with n nodes on a cell of half width h, function analytic and |f|<=B in the
# ellipse with semi-axis sum rho: error <= (64/15) h B rho^(-2n)/(1-rho^-2).  On an ellipse with Re z^2>=0: |z^2+kappa^2|>=kappa^2, so kappa^2|f|<=|F|<= sum |c_a||c_b| |z|^(2l) e^{-(al_a+al_b) Re z^2}; first cell [0,e], kappa>=8e: |z^2+kappa^2|>=kappa^2-|z|^2.
import sys,os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
import numpy as np, p1_weight, p2_point
def bound(F,edges,n,name):
    tot=0.
    for i,(a,b) in enumerate(zip(edges[:-1],edges[1:])):
        c,h=(a+b)/2,(b-a)/2; best=np.inf
        for rho in np.arange(1.5,12,.1):
            A,B=h*(rho+1/rho)/2,h*(rho-1/rho)/2; zm=c+A
            if a>0: re=(c-A)**2-B*B; ok=c-A>0 and re>=0; fac=1.
            else: re=-B*B; fac=1/(1-(zm/(8*b))**2) if zm<8*b else 0; ok=fac>0 # poles at distance kappa>=8b
            if ok: best=min(best,64/15*h*F(zm,re)*fac*rho**(-2.*n)/(1-rho**-2))
        tot+=best
    k=np.arange(edges[-1],edges[-1]+60,.5); tail=(.5*np.array([F(x+.5,x*x) for x in k])).sum(); print(name,'cells',len(edges)-1,'nodes per cell',n,'error of kappa^2 H and of D(0), all kappa: <= %.1e, k beyond %.0f: <= %.1e'%(tot,edges[-1],tail)); return tot+tail
sy=p1_weight.Sys(); al=sy.ch[0]['al']
F1=lambda z,re:max(sum(z**(2*l)*(np.abs(c['c'][n])@np.exp(-al*re))**2 for n,l in enumerate(c['ls'])) for c in sy.ch)
F2=lambda z,re:max(sum(z**(2*l)*(np.abs(c)@np.exp(-p2_point.AL*re))**2 for l,c in zip(p2_point.TT[t][3],p2_point.TT[t][4])) for t in range(p2_point.NT))
o=[bound(F1,p1_weight.KE,16,'first program')]
for km in (1.,1e-2,1e-4):
    b=[36.,28,22,17,13,10,7.5,5.5,4,3,2.2,1.6,1.1,.75,.5]
    while b[-1]>km/8: b.append(b[-1]/2)
    o.append(bound(F2,[0.]+b[::-1],14,'second program, smallest kappa %g'%km))
print('RESULT uniform quadrature error %.1e'%max(o),'OK' if max(o)<1e-9 else 'FAIL')
# Part 2: program 2 against closed forms (Gamma function, erfc) with 60 digits
import mpmath as mp, json; from p2_point import Hmat,D0,TT,NT,GRP
mp.mp.dps=60; d=json.load(open(HERE+'/data/strength.json')); al=[mp.mpf(x) for x in d['alpha']]; T=[(ch['name'],ch['ls'],c) for ch in d['channels'] for c in ch['c']]; f=mp.mpf(10)/9
def J(l,c,k2): # int k^(2l) e^{-c k^2}/(k^2+k2)
    k=mp.sqrt(k2); v=mp.pi/(2*k)*mp.exp(c*k2)*mp.erfc(k*mp.sqrt(c))
    for n in range(l): v=mp.gamma(n+mp.mpf(1)/2)/2/c**(n+mp.mpf(1)/2)-k2*v
    return v
def ex(t,u,k2): return f*sum(mp.mpf(p)*mp.mpf(q)*(mp.gamma(l+mp.mpf(1)/2)/2/(a+b)**(l+mp.mpf(1)/2) if k2 is None else J(l,a+b,k2)) for l,x,y in zip(T[t][1],T[t][2],T[u][2]) for a,p in zip(al,x) for b,q in zip(al,y))
e0=max(abs(float((1 if t==u else 0)-ex(t,u,None))-D0[t,u]) for g in GRP for t in g for u in g); print('D(0) error %.1e'%e0,'D(0) 1S0:',mp.nstr(1-ex(0,0,None),12)); w=0
for k2 in np.geomspace(1e-9,3e3,25): z=mp.mpf(float(k2)); h=Hmat(float(k2))[0]; w=max(w,max(abs(float(ex(t,t,z)/mp.mpf(float(h[t,t]))-1)) for t in range(NT)))
print('RESULT 25 values of kappa^2 from 1e-9 to 3e3: largest relative error of H %.1e'%w,'OK' if max(w,e0)<1e-11 else 'FAIL')
# Part 3: table of program 1 against closed forms in ball arithmetic
from p1_weight import *
from flint import arb, ctx
ctx.prec=200
def Ie(l,a,t): # int_0^inf k^(2l) e^{-a k^2}/(k^2+t) dk, t>0 : recursion I_l = M_{l-1}-t I_{l-1}, I_0=pi/(2 sqrt t) e^{a t} erfc(sqrt(a t))
    s=arb.pi()/(2*t.sqrt())*(a*t).exp()*(a*t).sqrt().erfc()
    for n in range(l): s=(arb.pi()).sqrt()*arb(2*n+1).gamma()/(arb(2)**(2*n)*arb(n+1).gamma())/(2*a**n*a.sqrt())-t*s  # int k^(2n)e^{-ak^2} = Gamma(n+1/2)/(2 a^(n+1/2)); Gamma(n+1/2)=sqrt(pi)(2n)!/(4^n n!)
    return s
def mom(l,a): return arb.pi().sqrt()*arb(2*l+1).gamma()/(arb(2)**(2*l)*arb(l+1).gamma())/(2*a**l*a.sqrt())
sy=Sys(); ev=Env(sy,.5); mx=0; md=0; big=0
for (i,j),v in ev.H.items():
    ci,cj=sy.ch[i],sy.ch[j]; pr=[(l,arb(float(x))*arb(float(y)),arb(float(a))+arb(float(b))) for n,l in enumerate(ci['ls']) for x,a in zip(ci['c'][n],ci['al']) for y,b in zip(cj['c'][n],cj['al'])]
    d=sum((c*mom(l,s) for l,c,s in pr),arb(0)); md=max(md,float(abs(d-arb(float(ev.gg[i,j].sum()))).upper()))
    for q in range(1,len(ev.t2),23):
        t=arb(float(ev.t2[q])); ex=sum((c*Ie(l,s,t) for l,c,s in pr),arb(0)); e=float((abs(ex-arb(float(v[q])))*t).upper()); mx=max(mx,e)
        if e>1e-9: big+=1
print('largest |D0 - exact| %.1e'%md,' largest t*|H - exact| %.1e'%mx,'D(0)',np.round(ev.D0,6).tolist()); print('RESULT table of program 1 against closed forms','OK' if big==0 and md<1e-12 else 'FAIL')
