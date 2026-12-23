"""PROGRAM A for the lattice consequence (mpmath interval arithmetic). Kapit-Mueller bosons, three-body on-site U, torus L1 x L2, phi L1 L2 integer.
Input: H_T^2 >= g H_T for shortest period >= l0 magnetic lengths. The constants gamma and E_* of the paper, section 'The lattice'. t = 1. usage: lattice_a.py table.txt"""
from mpmath import iv,mpf,floor,log10,mp
import math
iv.dps=40; mp.dps=40
def th1(x):
    q=iv.exp(-iv.pi/(2*x)); s=iv.mpf(1)
    for n in range(1,9): s+=2*q**(n*n)
    return s+iv.mpf([0,1])*(2*q**81/(1-q))
th=lambda x: th1(x)**2; gm=lambda x: 2-th(x)
def sg(c):
    q=iv.exp(-c); s=iv.mpf(0)
    for n in range(1,9): s+=2*q**(n*n)
    return (1+s+2*q**81/(1-q))**2-1                       # sum over g != 0 of exp(-c|g|^2/L^2), rectangle with both sides >= L
def dn(x,k=3):
    a=mpf(x.a)
    if a<=0: return 'none'
    e=int(floor(log10(a))); f=mpf(10)**(k-1-e); return mp.nstr(floor(a*f)/f,k)
def ff(n,k): return math.prod(n-i for i in range(k))
def constants(p,q,L,g,commens):
    phi=iv.mpf(p)/q; L=iv.mpf(L); B=2*iv.pi*phi; z1=sg(B*L*L/4); z=sg(B*L*L/8); z2=sg(B*L*L/16); e3=2*((1+sg(B*L*L/12))**2-1); kp,km=1+z1,1-z1
    tau=th(phi)/gm(phi)-1; T=1+tau; t=km/(18*kp*T**2); c=iv.mpf(max(mpf((n-t*ff(n,3)).b) for n in range(0,14)))
    sig=tau*T*9*c*kp**2+tau*T*(2+tau)*(1+e3); G=(g-sig)/T/gm(phi)**3; gam=phi**2/3*gm(3*phi)*G
    dl=(1+z)*iv.exp(-iv.pi*L/8)/(2-th(2*phi))+z2/(2-th(phi)); pm,pp=(phi,phi) if commens else (phi*(1-dl),phi*(1+dl)); r=pp/pm; cq=1/(1-r/2)
    Db=gm(1-phi)/(1-phi); A1=iv.mpf('0.9')*cq/pm+(iv.mpf('10.8')*cq*pp**2/pm+90*pp**2)/gam
    A2=(1-pm)*(iv.mpf('0.36')*cq/pm**2+(iv.mpf('4.32')*cq*pp**2/pm**2+iv.mpf('14.4')*pp)/gam); A3=(1-pm)**2/gam; s=(1+A1+A2/2+A3/3)/Db
    return tau,sig,gam,1/(1/gam+s),1/s,dl
above=lambda x,v: mpf(x.a)>=mpf(iv.mpf(v).b)
def size_ok(p,q,L,g): return mpf((iv.mpf(L)*iv.sqrt(2*iv.pi*iv.mpf(p)/q)).a)>={'0.05':14.5,'0.05205':16}[g]
import sys
from decimal import Decimal
bad=0
def chk(name,good):
    global bad; bad+=(not good); print('CHECK %s %s'%('PASS' if good else 'FAIL',name),flush=True)
def next_up(x): m,e=x.split('e'); return str(Decimal(m)+Decimal('0.01'))+'e'+e
for l in open(sys.argv[1]):
    if not l.startswith('lattice'): continue
    f,L,g,*pr=l.split()[1:]; p,q=map(int,f.split('/')); L=int(L); r=constants(p,q,L,iv.mpf(g),False)[2:5]
    chk('flux %s: %d is the smallest side allowed for g = %s'%(f,L,g),size_ok(p,q,L,g) and not size_ok(p,q,L-1,g))
    for name,x,v in zip(('band-projected, units of U','U = t','U = infinity'),r,pr):
        chk('flux %s, sides >= %d, %s: gap >= %s'%(f,L,name,v),above(x,v)); chk('  %s is refused'%next_up(v),not above(x,next_up(v)))
r=constants(2,11,iv.mpf('14.5')/iv.sqrt(4*iv.pi/11),iv.mpf('0.05'),False)
chk('flux 2/11, side 14.5 magnetic lengths: sigma < 0.0370, delta < 0.01',mpf(r[1].b)<mpf('0.0370') and mpf(r[5].b)<mpf('0.01'))
print('RESULT lattice A '+('PASS' if bad==0 else 'FAIL'))
