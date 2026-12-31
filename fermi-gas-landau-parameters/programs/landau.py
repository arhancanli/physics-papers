# The three numbers: second differences of the energy, the free gas, the second-order coefficients. Floating point; no proof.
import sys, math, resource
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq
pi=math.pi; L2=math.log(2); bad=0
def test(name,ok,info=''):
    global bad
    bad+=not ok; print('test',name,'ok' if ok else 'FAIL',info)
def control(name,wrong_ok): print('CONTROL',name+':','ACCEPTED' if wrong_ok else 'refused')
rho=1/(3*pi**2); kF=1.0; N0=kF/(2*pi**2)                     # k_F = 1, so k_F a = a and T_F = 1
e0=lambda r1,r2: .6*(6*pi**2)**(2/3)*(r1**(5/3)+r2**(5/3))
def Ds(e,k): return (e(rho*(1+k)/2,rho*(1+k)/2)-2*e(rho/2,rho/2)+e(rho*(1-k)/2,rho*(1-k)/2))/(k*rho)**2
def Da(e,k): return 2*(e(rho*(1+k)/2,rho*(1-k)/2)-e(rho/2,rho/2))/(k*rho)**2
Phi=lambda k: .9*((1+k)**(5/3)+(1-k)**(5/3)-2)/k**2
ks=[.05,.1,.2,.3,.4,.5]
test('free gas: both differences are Phi(kappa)',all(abs(N0*D(e0,k)-Phi(k))<1e-9 for k in ks for D in (Ds,Da)))
test('1 <= Phi <= 1+kappa^2/20',all(1<=Phi(k)<=1+k*k/20 for k in ks),'Phi(.5)=%.6f'%Phi(.5))
# first order: energy 8 pi a r1 r2 against Landau's relations F = N(0)(f_uu +- f_ud)/2 with f_uu = 0, f_ud = 8 pi a
a=.01; e1=lambda r1,r2: 8*pi*a*r1*r2
Fs=N0*(0+8*pi*a)/2; Fa=N0*(0-8*pi*a)/2
test('F0s=+2 k_F a/pi, F0a=-2 k_F a/pi',abs(Fs-2*a/pi)<1e-15 and abs(Fa+2*a/pi)<1e-15)
ok=lambda c,s: all(abs(N0*Ds(lambda x,y:c*pi*a*x*y,k)-2*a/pi)<1e-12 and abs(N0*Da(lambda x,y:c*pi*a*x*y,k)-s*2*a/pi)<1e-12 for k in ks)
test('first-order term by differences, every step kappa',ok(8,-1))
control('energy 4 pi a r1 r2 (half of the coupling)',ok(4,-1))
control('susceptibility changed with the sign of the compressibility',ok(8,1))
# second order: F(x) as printed in arXiv 2505.22340, eq. (1.5)
def F(x):
    y=x**(1/3); p=(1-y)**4*(1+4*y+4*y*y+y**3)
    lg=0. if y==1 else p*math.log(abs(1-y)/(1+y))
    return (6*pi**2)**(1/3)/35*(16*x**(7/3)*math.log(x)-48*(x**(7/3)+1)*math.log(1+y)+6*(15*y-4*y**2+33*x+33*y**4-4*y**5+15*x*x)+21*lg)
test('factor (1-y)^4(1+4y+4y^2+y^3) of the logarithm',all(abs((1-y)**4*(1+4*y+4*y*y+y**3)-(1-6*y**2+5*y**3+5*y**4-6*y**5+y**7))<1e-13 for y in (.3,.7,1.1,2)))
test('F(1)=(48/35)(11-2 ln 2)(6 pi^2)^(1/3)',abs(F(1.)-48/35*(11-2*L2)*(6*pi**2)**(1/3))<1e-12)
test('r1^(7/3)F(r2/r1) is symmetric',all(abs(F(x)-x**(7/3)*F(1/x))<1e-11*F(x) for x in (.35,.6,.9,1.7,2.8)))
e2=lambda r1,r2: r1**(7/3)*F(r2/r1)                            # times a^2
cs=8*(11-2*L2)/(15*pi**2); ca=-16*(2+L2)/(15*pi**2); cm=8*(7*L2-1)/(15*pi**2)
P2=lambda k: ((1+k)**(7/3)+(1-k)**(7/3)-2)/k**2*9/28
test('density: second order = c_s Phi_2(kappa)',all(abs(N0*Ds(e2,k)-cs*P2(k))<1e-9 for k in ks),'c_s=%.4f Phi_2(.5)=%.4f'%(cs,P2(.5)))
g=[N0*Da(e2,k)/ca for k in (.2,.1,.05,.025)]
test('polarisation: second order -> c_a',abs(g[-1]-1)<2e-3 and all(abs(g[i+1]-1)<abs(g[i]-1)/2.5 for i in range(3)),'c_a=%.4f ratios '%ca+' '.join('%.5f'%x for x in g))
control('c_a with 2-ln 2 instead of 2+ln 2',abs(N0*Da(e2,.025)/(-16*(2-L2)/(15*pi**2))-1)<2e-3)
# textbook Landau parameters (arXiv 1007.4504, eqs. 5-7) give the same two coefficients
s2=8*(2+L2)/(3*pi**2); a2=-8*(1-L2)/(3*pi**2)
test('textbook parameters reproduce c_s and c_a',abs(s2-cm-cs)<1e-12 and abs(a2-cm-ca)<1e-12,'c_m=%.4f'%cm)
# free gas at T>0 (k_F=T_F=1): entropy, integrated entropy
fd=lambda x: 1/(1+math.exp(min(x,700)))
def I(fn,T,mu): return quad(fn,0,max(0,mu)+45*T,points=sorted({max(mu,0),max(mu-8*T,0),max(mu+8*T,0)}),limit=400,epsabs=1e-13,epsrel=1e-12)[0]
def free(T):
    n=lambda mu: I(lambda E: math.sqrt(E)*fd((E-mu)/T),T,mu)/(2*pi**2)
    mu=brentq(lambda m:n(m)-rho,-5,1.2,xtol=1e-14); u=I(lambda E: E**1.5*fd((E-mu)/T),T,mu)/(2*pi**2)
    p=2*u/3; f=mu*rho-p; return f,(u-f)/T
ts=[.02,.05,.1,.2,.3]; v={t:free(t) for t in ts}; f00=.6*rho; g0=1/6
r1=[v[t][1]/(pi**2/2*rho*t) for t in ts]; r2=[2*(f00-v[t][0])/t**2/g0 for t in ts]
test('free entropy = (pi^2/2) rho t (1-(pi^2/10)t^2+..)',all(abs(r-1+pi**2/10*t*t)<12*t**4 for r,t in zip(r1,ts)),' '.join('%.4f'%r for r in r1))
test('integrated entropy: Psi = 1-(pi^2/20)t^2+..',all(abs(r-1+pi**2/20*t*t)<12*t**4 for r,t in zip(r2,ts)),' '.join('%.4f'%r for r in r2))
control('integrated entropy with -(pi^2/10) t^2',abs(r2[2]-1+pi**2/10*.01)<12e-4)
# at fixed chemical potential mu=1 a first-order term is there: -(2/(3 pi)) a sqrt(mu)
def gc(T): return I(lambda E: math.sqrt(E)*fd((E-1)/T),T,1.)/(2*pi**2), I(lambda E: E**1.5*fd((E-1)/T),T,1.)/(3*pi**2)
q=[]
for T in (.1,.05,.025):
    n,p=gc(T); q.append(2*pi*(n*n-rho**2)/(p-2*f00/3)/(2/(3*pi)))
test('fixed mu: ratio to 2/(3 pi) -> 1',abs(q[-1]-1)<3e-3 and abs(q[2]-1)<abs(q[1]-1)<abs(q[0]-1),' '.join('%.5f'%x for x in q))
for x in (.05,.1,.2): print('NUMBERS k_F a=%.2f: stiffness %.4f (second order %.4f), inverse susceptibility %.4f (%.4f), heat 1 (expected, not proved: %.4f)'%(x,1+2*x/pi,1+2*x/pi+cs*x*x,1-2*x/pi,1-2*x/pi+ca*x*x,1+cm*x*x))
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
print('RESULT ok' if not bad else 'RESULT FAILED')
