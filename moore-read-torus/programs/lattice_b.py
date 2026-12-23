"""PROGRAM B for the lattice consequence, written separately (python-flint balls, theta values from image sums, formulas entered from the text again)."""
from flint import arb,ctx
import math
ctx.prec=200; pi=arb.pi(); half=arb(1)/2
def theta2(x):                                             # (sum_n exp(-pi n^2/(2x)))^2 by Jacobi inversion: sum = sqrt(2x) sum_m exp(-2 pi m^2 x)
    s=arb(1); m=1
    while m<200:
        t=2*(-2*pi*m*m*x).exp(); s+=t; m+=1
        if t<arb(2)**-190: break
    s=s+arb(0,arb(2)**-180); return 2*x*s*s
def images(c):                                             # sum_{(m,n) != 0} exp(-c (m^2+n^2)), upper bound: finite box + tail
    s=arb(0)
    for m in range(-6,7):
        for n in range(-6,7):
            if m or n: s+=(-c*(m*m+n*n)).exp()
    return s+100*(-49*c).exp()
low=lambda x: float(x.lower()); 
def run(p,q,L,g,integer):
    phi=arb(p)/q; ell2=1/(2*pi*phi); X=arb(L*L)/ell2
    s4,s8,s12,s16=[images(X/k) for k in (4,8,12,16)]; a,b=1-s4,1+s4; vmax=1+2*(2*s12+s12**2)
    gp=theta2(phi); gmn=2-gp; T=gp/gmn; tau=T-1
    slope=a/(18*b*T*T); c=max((arb(n)-slope*n*(n-1)*(n-2)).upper() for n in range(13)); c=arb(c)
    loss=T*tau*(9*c*b*b)+((T**3)-T)*vmax                   # tau(1+tau)(2+tau) = T^3 - T
    H=(g-loss)/T; gam=phi*phi/3*(2-theta2(3*phi))*H/gmn**3
    d=arb(0) if integer else (1+s8)*(-pi*L/8).exp()/(2-theta2(2*phi))+s16/gmn
    lo,hi=phi*(1-d),phi*(1+d); cq=2/(2-hi/lo); bg=(2-theta2(1-phi))/(1-phi)
    C0a,C0b=cq,12*cq*hi*hi                                 # C_0 <= C0a H_P^2 + C0b H_P
    A1=(C0a*arb(9)/10/lo)+(C0b*arb(9)/10/lo+90*hi*hi)/gam
    A2=(1-lo)*((C0a*arb(9)/25/lo**2)+(C0b*arb(9)/25/lo**2+arb(72)/5*hi)/gam); A3=(1-lo)**2/gam
    S=(1+A1+A2/2+A3/3)/bg; return loss,gam,1/(1/gam+S),1/S
above=lambda x,v: bool(x>arb(v))
def size_ok(p,q,L,g): return bool(arb(L)*(2*pi*p/arb(q)).sqrt()>={'0.05':arb(29)/2,'0.05205':arb(16)}[g])
import sys
from decimal import Decimal
bad=0
def chk(name,good):
    global bad; bad+=(not good); print('CHECK %s %s'%('PASS' if good else 'FAIL',name),flush=True)
def next_up(x): m,e=x.split('e'); return str(Decimal(m)+Decimal('0.01'))+'e'+e
for l in open(sys.argv[1]):
    if not l.startswith('lattice'): continue
    f,L,g,*pr=l.split()[1:]; p,q=map(int,f.split('/')); L=int(L); r=run(p,q,L,arb(g),False)[1:]
    chk('flux %s: %d is the smallest side allowed for g = %s'%(f,L,g),size_ok(p,q,L,g) and not size_ok(p,q,L-1,g))
    for name,x,v in zip(('band-projected, units of U','U = t','U = infinity'),r,pr):
        chk('flux %s, sides >= %d, %s: gap >= %s'%(f,L,name,v),above(x,v)); chk('  %s is refused'%next_up(v),not above(x,next_up(v)))
r=run(2,11,arb('14.5')/(4*pi/11).sqrt(),arb('0.05'),False)
chk('flux 2/11, side 14.5 magnetic lengths: sigma < 0.0370',bool(r[0]<arb('0.0370')))
print('RESULT lattice B '+('PASS' if bad==0 else 'FAIL'))
