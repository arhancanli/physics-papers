# Statements that are false or out of reach must be refused, and for the right reason.  Floating point except for the bounds of programs A and B.
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from math import pi,log,sqrt
from scipy.special import gammaincc,gamma,erfc,exp1
from flint import arb
import cert_a as A, cert_b as B
ok=True
def say(name,cond):
    global ok; ok&=bool(cond); print(('refused as it must be: ' if cond else 'WRONG: ')+name,flush=True)
# 1. temperature or constant too large: one single point of the parameters, fine list of multipliers; so the refusal has nothing to do with the size of a box
eta=[float(x) for x in np.geomspace(.02,1.4,40)]
for nm in ('sq','tri','fcc','bcc'):
    ths,th,s,mk=A.CASES[nm]; L=mk(); S=B.CASE[nm][2]()
    for what,f,c in (('temperature multiplied by 3',3.,s),('constant 0.95 instead of %s'%s,1.,.95)):
        T=A.law(th*f,L.P); T2=B.Temp(int(round(th*100*f)),100,S.P); ws=(0.,.1,.3,.6,1.); a=min(A.box(L,.5,.5,w,w,c,T,eta,goal=9.) for w in ws); b=min(B.prove(S,(.5,.5,w,w),(int(round(c*100)),100),T2,eta,enough=9.) for w in ws)
        say('%s, %s: at density 1/2 the best margin is %.3f (A), %.3f (B)'%(nm,what,a,b),a<0 and b<0)
    L=S=None
# 2. order at T>0 needs a finite integral of 1/omega.  Shells 2^-j-1<|k|<=2^-j: the contributions must decrease geometrically.
def gf(s,z): return z**-s*gammaincc(s,z)*gamma(s) if s>0 else (exp1(z) if s==0 else (z*gf(s+1,z)-np.exp(-z))/s)
def omega(alpha,u1,u2):                                                # square lattice, 1-that(k)/that(0), k=2 pi u, Ewald
    e=np.zeros_like(u1); z=-2/alpha
    for a in range(-5,6):
        for b in range(-5,6):
            q=a*a+b*b
            if 0<q<13: g=gf(alpha/2,pi*q); e+=g*(1-np.cos(2*pi*(a*u1+b*u2))); z+=g
            Q=(a+u1)**2+(b+u2)**2; q0=q if q else 0
            f0=gf((2-alpha)/2,pi*q) if q else 2/(alpha-2); e+=f0-gf((2-alpha)/2,pi*np.maximum(Q,1e-300)); z+=f0
    return e/z
t,w=np.polynomial.legendre.leggauss(12); th=(np.arange(16)+.5)/16*2*pi; rows={}
for name,al in (('alpha=3',3.),('alpha=3.5',3.5),('alpha=4',4.),('alpha=4.5',4.5),('nearest neighbours',0)):
    I=[]
    for j in range(1,12):
        r=2.**-j*(.75+.25*t); X,Y=np.outer(r,np.cos(th)),np.outer(r,np.sin(th)); o=omega(al,X/2/pi,Y/2/pi) if al else (2-np.cos(X)-np.cos(Y))/2; I.append(float((w*.25*2.**-j*r)@(1/o).mean(1)*2*pi/(4*pi*pi)))
    rows[name]=I; print('integral of 1/omega over the shells j=1,3,5,7,9,11, square lattice, %s:'%name,' '.join('%.5f'%I[j] for j in (0,2,4,6,8,10)))
lim={k:v[-1]/v[-2] for k,v in rows.items()}; harm=(1/rows['alpha=4'][-1]-1/rows['alpha=4'][-3])/2
print('ratio of the last two shells:',{k:round(v,3) for k,v in lim.items()},'; alpha=4: 1/contribution grows by %.3f per shell, so the sum diverges like a harmonic series'%harm)
say('T>0 for alpha=4.5 and for nearest neighbours in d=2: the shells do not decrease, the thermal integral is infinite',lim['alpha=4.5']>.98 and lim['nearest neighbours']>.98); say('T>0 for alpha=4: the shells decrease only like 1/j',harm>.5 and lim['alpha=4']>.85)
ok&=lim['alpha=3']<.51 and lim['alpha=3.5']<.72; print('accepted: alpha=3 and 3.5, ratios close to 2^(alpha-4) = 0.5, 0.707')
# a lower bound for nearest neighbours: 1-cos x<=x^2/2, hence omega<=|k|^2/4 and every shell contributes at least (2/pi) ln 2
low=float((arb(2).log()/(2*arb.pi())*4).lower()); print('lower bound in ball arithmetic: nearest neighbours, every shell contributes at least %.4f'%low); ok&=low>.4 and min(rows['nearest neighbours'])>=low
# program A with this infinite integral in the central square: no margin at T>0
L=A.Plane(0,N=64,lev=5,nodes=30); L.I1=float('inf'); m=A.box(L,.5,.5,0.,0.,.01,A.law(1e-6,2),eta,steps=0); say('program A with an infinite thermal integral in the central square, T=1e-6: margin %s'%m,m==-9.); L=None
# 3. d=2, nearest neighbours, T=0: the criterion itself is not good enough at any density tested (on the square lattice order is known, by other methods)
n=400; x=(np.arange(n)+.5)/n*2*pi-pi; X,Y=np.meshgrid(x[n//2:],x)
for nm,c in (('square',[np.cos(X),np.cos(Y)]),('triangular',[np.cos(X),np.cos(Y),np.cos(X-Y)])):
    o=1-sum(c)/len(c); ca=sum(abs(q) for q in c)/len(c); out=[]
    for r in (.5,.25,.05,.005):
        E=r-r*r; zb=1-2*r; b=-9
        for v in (.1,.2,.4,.7,1.):
            for e in np.geomspace(.01,1.4,60): a=.5*np.maximum(np.sqrt(E/(.02*r*(1-r))*((2*E+4*E*E*ca+zb*r*v)/o+zb*zb))-zb,0); b=max(b,(e*(r-.02*r*(1-r))-r*r-np.mean(np.maximum(e-o,0)*a))/(e*r))
        out.append(b)
    say('T=0, d=2, nearest neighbours, %s lattice, constant 0.02: best margins at density 0.5, 0.25, 0.05, 0.005: '%nm+' '.join('%.2f'%q for q in out),max(out)<0)
print('RESULT controls '+('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
