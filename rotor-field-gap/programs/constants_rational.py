# The conditions of constants_interval.py, written separately, with rational numbers only (fractions.Fraction).
# With the word control: too weak couplings; then the output is REFUSED and the exit status 1.
import sys; CONTROL='control' in sys.argv[1:]
# The bounds are one-sided rational numbers: xu(x) >= exp(x) and xd(x) <= exp(x).
from fractions import Fraction as F
from math import factorial
PIu=F(355,113); PId=F(333,106)        # 333/106 < pi < 355/113
def series(y,n):                      # partial sum of exp for 0<=y<=1
    return sum(y**k/factorial(k) for k in range(n+1))
def rnd(x,up):                        # shorten to 60 digits, one-sided
    k=10**60; n=x.numerator*k//x.denominator
    return F(n+(1 if up else 0),k)
def xpos(y,up):
    y=F(y); m=1
    while y/m>1: m*=2
    z=y/m; t=series(z,25)+(2*z**26/factorial(26) if up else 0); t=rnd(t,up)
    while m>1: t=rnd(t*t,up); m//=2
    return t
def xu(x): x=F(x); return xpos(x,True) if x>=0 else 1/xpos(-x,False)
def xd(x): x=F(x); return xpos(x,False) if x>=0 else 1/xpos(-x,True)
def powu(x,tau):                      # upper bound of x**(1-tau), 0<x<1: x * exp(tau*ln(1/x)); ln(1/x) <= k with exp(k)>=1/x
    k=0
    while xd(k)<1/x: k+=1
    return x*xu(tau*k)
good=[]
def T(name,c,val=''): good.append(bool(c)); print(('pass ' if c else 'FAIL ')+name,val)
def gap(tag,s,sM,sLm,lam,us,mu,a,sOverLam,Zguess):
    s,sM,sLm,lam,us,mu,a,sl,Z=map(F,(s,sM,sLm,lam,us,mu,a,sOverLam,Zguess)); u=us/s
    k=F(999,1000); C=100; tau=C/lam; ln2=F(6932,10000); e=xu(1)
    T(tag+' supermartingale',k*k*(1+24*u)+k*(1+4*u)/(2*lam)<=1)
    T(tag+' positivity c1,c2',2/s<=1 and 24*u/(36*us)<=1)
    A4=xu(4*(C*sl*(1-k)+tau*ln2)/2+tau*ln2); A6=xu(6*(C*sl*(1-k)+tau*ln2)/2+tau*ln2)
    wY=powu(e/(1/(2*PIu**2*sM)-1),tau)*A4
    wX=powu(e/(1/(36*us)-1),tau)*A6
    wN=powu(xu(-PId**2*sLm+2*PIu**2*sM),tau)*A4
    th=1-2/(1+xd(2*k*s))
    wD=2*xu(-C*k*th+C*sl*(k*(1+4*u)+1)/2+6*(C*sl*(1-k)+tau*ln2))
    G=xu(a)*(1+a/3)**2; g=G*(1+Z)
    T(tag+' cluster sum <= Z',4*(wY+wN)*g**5+2*wX*g**6+13*wD*g**17<=Z)
    tot=xu(mu)*(xu(-s*(1-F(5,8)/lam))*G+Z)
    T(tag+' polymer sum <= a/3',tot<a/3,float(3*tot/a))
if CONTROL:
    gap('control',F(62,10),F(62,10)/400000,F(62,50),80000,F(62,10)/10**6*F(1,2),F(155,100),F(15,100),F(62,10)/80000,F(16,1000))
    print('NOT REFUSED' if all(good) else 'REFUSED'); raise SystemExit(0 if all(good) else 1)
gap('range (i)  ',F(62,10),F(62,10)/2000000,F(62,50),400000,F(31,10)/10**6,F(155,100),F(15,100),F(62,10)/400000,F(7,1000))
gap('range (ii) ',F(82,10),F(82,10)/10**8,F(82,50),2*10**7,F(82,10)/10**8,F(41,10),F(2,10),F(82,10)/(2*10**7),F(3,10000))
gap('range (iii)',5,F(5,10**6),F(12,10),300000,F(1,10**7),1,F(2,10),F(75,1000),F(8,1000))
a=F(3,10); G=xu(a)*(1+a/3)**2; eps=xu(F(35,10)/1300)-1; Z=F(48,1000)
T('Theorem 1.2: cluster sum',6*eps*(G*(1+Z))**2<=Z); T('Theorem 1.2: polymer sum',xu(-F(35,10))*G+Z<=a/3)
x4=xu(2)*F(13,100)**4; T('Theorem 1.2: x<=0.4',x4<=F(4,10)**4); C1=a/7*1024*x4; T('Theorem 1.2: C1<=0.1',C1<=F(1,10),float(C1))
T('Theorem 1.2: 1.06',F(106,100)**2*(1-C1)>=1); T('Theorem 1.2: 5/N',F(106,100)**2*2*PIu**2<=25)
print('RESULT constants_rational','PASS' if all(good) else 'FAIL'); raise SystemExit(0 if all(good) else 1)
