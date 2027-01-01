"""Every number of the paper that is not in the other logs. Floating point; roots by bisection. t = 1."""
import math
from math import exp, log, sqrt, cosh
import numpy as np
def i0(x,n=4000):                                   # e^-x I_0(x)
    th=(np.arange(n)+.5)*math.pi/n; return float(np.mean(np.exp(x*(np.cos(th)-1))))
def P(J,T,nu=0.): X=exp(-(J/2-abs(nu))/T); return 16*(1+X)**15*exp(-(J+abs(nu))/T)
def chiT(J,T): X=exp(-J/2/T); return 4*(1+X)**14*exp(-J/T)
def root(f,a,b):
    for _ in range(200):
        m=(a+b)/2
        if f(m)>0: b=m
        else: a=m
    return a
r5=root(lambda T:P(1,T)-.5,.01,1);r1=root(lambda T:P(1,T)/(1+P(1,T))-.01,.01,1); Tn=6/log(2)
print(f'bound for broken sites at nu = 0: pi <= 1/2 up to T = {math.floor(r5*1e4)/1e4} J, pi/(1+pi) <= 1/100 up to T = {math.floor(r1*1e4)/1e4} J; pi at .1300 J, .2300 J = {P(1,.13):.6f}, {P(1,.23):.3f}')
print(f'no pair order above T = {Tn:.4f} t; window needs J/t > {Tn/r5:.1f} (1/2), {Tn/r1:.1f} (1/100)')
for J in (100,50,24): print(f'  J = {J} t: broken <= 1/100 up to T = {math.floor(r1*J*100)/100} t, pi <= 1/2 up to {math.floor(r5*J*100)/100} t')
print(f'J = 100 t, T = {Tn:.2f} t: broken <= {P(100,Tn):.1e}, T chi <= {chiT(100,Tn):.1e}')
def sumx(K,T):                                      # flux sum per site, divided by x^4; tail n > 400 is a geometric series below 1e-60
    x=exp(-K/T); return 3+sum(3*5.**(n-2)/n*x**(n-4) for n in range(6,400,2))
print(f'flux sum / x^4: K = 2.65 T: {sumx(2.65,1):.4f}, K = 8 T: {sumx(8,1):.5f}')
def w(T,J,K,U): return (3.01 if K>=8*T else 4.8)*exp(-4*K/T)+2**18*P(J,T)+96*exp(-U/T)
for V in (1e22,1e23): print(f'V = {V:.0e}: w V <= 1 if K >= {log(3*3.01*V)/4:.2f} T, J >= {root(lambda j:-(3*2**18*P(j,1)*V-1),1,200):.2f} T, U >= {log(288*V):.2f} T')
n0={.05:.1241,.1:.1142,.2:.0945,.3:.0748,.4:.0552,.5:.0356,.6:.0161}
for T in (.1,.3,.6):
    ww=w(T,100,10,60); print(f'example J = 100, K = 10, U = 60, T = {T}: 1/w = {1/ww:.1e}; N >= {n0[T]**2/16*exp(-ww*1e23):.2e} for V <= 1e23')
for T in (8.66,9,10,13):
    k=.5*exp(6/T); print(f'T = {T}: k0 = {k:.4f}, N <= {1+2*(k/(1-k))**2:.3g}/V')
s=np.linspace(1,400,4000); q=min(i0(2*x)*sqrt(4*math.pi*x) for x in (1,2,3,5,10,30,100,300)); Q=(.9999/sqrt(4*math.pi))**3
c=min(Q/(1+Q*(x**-1.5+12*x**-.5)) for x in s); q1=i0(2)**3
print(f'small doping: min of e^-2s I0(2s) sqrt(4 pi s) = {q:.5f}; constant {c:.5f} at s = 1, power {c**(-2/3):.2f}; bound at T = t: {q1/(1+13*q1):.4f}')
def eta(T,nu=0.): ze=exp(nu/T)/(1+exp(nu/T)); return -log((1-ze*exp(6/T))*(1-ze*exp(-6/T))/(1-ze)**2)/12
for T in (10,20,40): print(f'T = {T}: eta* = {eta(T):.5f}, |delta - zeta| <= {sqrt(eta(T)/2):.4f}; zeta(nu=-T) = {1/(1+math.e):.4f}, so delta(-T) <= {1/(1+math.e)+sqrt(eta(T)/2):.4f}')
print('pair weight for J = U = K = inf at delta = .1: put in, taken out, ratio',.01,.81,f'{(.1/.9)**2:.4f}; part outside +-w: 144 (t/w)^2 =',144/50**2,'at w = 50 t')
