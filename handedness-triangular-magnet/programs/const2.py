# constants, program 2: the same conditions, written separately, exact rational arithmetic only; also for x = 1/gamma = 5/4, 2, 10, 1000
# usage: python3 const2.py        standard library only; last line must be RESULT ok
from fractions import Fraction as Q
from math import isqrt
def e_bounds(q,N=60):            # lower, upper bound of exp(q), q>=0 rational
    k=max(1,int(q)+1); r=q/k; s=t=Q(1)
    for i in range(1,N): t=t*r/i; s+=t; 
    lo=s; hi=s+2*t*r/N; f=lambda v,up: Q((v.numerator*10**60)//v.denominator+(1 if up else 0),10**60)
    lo,hi=f(lo,0),f(hi,1); L=H=Q(1)
    for _ in range(k): L=f(L*lo,0); H=f(H*hi,1)
    return L,H
def ln_up(q):                    # rational u with exp(u)>=q
    lo,hi=Q(0),Q(200)
    for _ in range(60):
        m=(lo+hi)/2
        if e_bounds(m)[0]>=q: hi=m
        else: lo=m
    return hi
def sq(q,up): n=q.numerator*q.denominator*10**40; s=isqrt(n); return Q(s+(1 if up else 0),q.denominator*10**20)
PL,PU=Q(314159265358979,10**14),Q(314159265358980,10**14)
ok=[]
def T(name,cond,val): ok.append(bool(cond)); print("%-46s %.6g %s"%(name,float(val),"ok" if cond else "FAIL"))
# classical theorem: delta^2 = exp(-b/2)/zeta
def d2(b,sph): 
    iz=(PU*b*e_bounds(1+Q(3,10*b))[1]) if sph else PU*sq(Q(b),1)*e_bounds(Q(1,2))[1]
    return iz/e_bounds(Q(b,2))[0], iz
for b,sp in((14,0),(18,1)): v,_=d2(b,sp); T("49 delta^2, b=%d"%b,49*v<1,49*v)
def spont(b,sp,c):
    v,iz=d2(b,sp); d=sq(v,1); y=7*d; P=d+d**3+sum((n-1)*6*Q(7)**(n-2)*d**n for n in range(4,60))+6*Q(60)*y**60/(1-y)**2
    return 1-c*ln_up(iz)/(2*b)-2*P
v=spont(20,0,4); T("spontaneous chirality planar b=20 > 3/5",v>Q(3,5),v); v=spont(30,1,8); T("vectors b=30 > 1/5",v>Q(1,5),v)
# quantum theorem for several x; powers of x by rational upper/lower bounds through 100th roots
def pw(x,p100,up):               # x^(p100/100) bounds
    lo,hi=Q(1),Q(10)**80
    n=x**p100
    a=0; k=10**12; 
    lo_i,hi_i=0,10**12*10**40
    while hi_i-lo_i>1:
        m=(lo_i+hi_i)//2
        if Q(m,k)**100<=n: lo_i=m
        else: hi_i=m
    return Q(hi_i if up else lo_i,k)
sig0=None
def sigma_up(w):                 # exact sum to 10^4, then 2/j <= int dt/t ; ln bounded through ln_up
    s=sum((Q(2*10**30//j+1,10**30) for j in range(1,10002,2)),Q(0)); return s+ln_up(Q(w,10001))
for x in (Q(1),Q(5,4),Q(2),Q(10),Q(1000)):
    w=int(6*10**7*pw(x,212,1))+1; w+= (w+1)%2; R=int(7*10**12*pw(x,324,1))+1; l=R+w+3; eg=Q(13*10**8)*pw(x,124,0); n=Q(R,w); s=sigma_up(w)
    th=8*102*s*x/n+8*216*(eg*x+Q(3,4))*x/R+8*12*s*Q(l,w)**2/(n*eg)
    S=10**20*x**6; b=10**20*x**6; a=Q(1,10**20)/x**6
    th2=(9*Q(l+1)**2*(6/S+3*a+ln_up(2/a)/b)+Q(17)/b)/eg; tau=Q(171829,10**5); dc=43740*(1+9*tau*x)*tau**2*x*x*Q(l)**2/S**2/eg
    T("x=%s theta+theta'+rest"%x,th+th2+dc+4*tau*x/b<1,th+th2); T("   regular, exponent",40*x*eg<l and Q(l,60)-4*tau*x*eg>10**11, Q(l,60)-4*tau*x*eg)
w=35*10**6+1; R=29*10**11; l=R+w+3; eg=Q(7*10**8); n=Q(R,w); s=sigma_up(w); S=Q(4*10**18); tau=Q(171829,10**5)
th=8*102*s/n+8*216*(eg+Q(3,4))/R+8*12*s*Q(l,w)**2/(n*eg); th2=9*Q(l+1)**2*6/S/eg; dc=43740*(1+9*tau)*tau**2*Q(l)**2/S**2/eg
T("remark, S = 4e18: theta+theta'+rest",th+th2+dc<Q(99,100) and th<Q(82,100) and th2<Q(17,100),th+th2); T("   regular, exponent",40*eg<l and Q(l,60)-4*tau*eg>10**10,Q(l,60)-4*tau*eg)
print("RESULT","ok" if all(ok) else "FAIL",len(ok))
