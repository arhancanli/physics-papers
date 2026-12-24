# Used by the proof of Theorem 2.6.  The sum of Appendix A.8 in ball arithmetic: gain minus noise minus all losses and errors.
# usage: block2_sum.py blockII.json lambda c1 s theta1 a      proves that the coefficient of sum W, with the correction for finite L >= 1e5, is at least a,
#        and that the additive constant is at most 1/2; otherwise it ends with REFUSED.  Own counts of the chains of bonds, own lattice integral.
# Only the maximum of the star operator over the patterns of weights is taken in double precision (factor 1+1e-9).
import json,sys
from flint import arb,arb_mat,fmpq,ctx,acb_mat
from math import comb
import numpy as np
ctx.prec=160
T=json.load(open(sys.argv[1])); q=lambda s:arb(s); lam,c1,s,th,claim=[arb(x) for x in sys.argv[2:7]]
t={k:(arb(repr(v)) if not isinstance(v,list) else [arb(repr(x)) for x in v]) for k,v in T.items()}
up=lambda x:arb(x.upper()); fac=lambda n:arb(n).gamma()*n if n>0 else arb(1)
# ---- chains: points coded as integers x+32y+1024z on a torus of side 32 (no wrapping for 4 bonds)
S=32; dirs=(1,S,S*S)
def nb(p):
    c=[p%S,p//S%S,p//S//S]; o=[]
    for m in range(3):
        for e in (1,-1):
            d=c[:]; d[m]=(d[m]+e)%S; o.append(d[0]+S*d[1]+S*S*d[2])
    return o
NB={}
def bonds(p):
    if p not in NB: NB[p]=[(min(p,r),max(p,r)) for r in nb(p)]
    return NB[p]
o=16+S*16+S*S*16; start=[(o,o+d) for d in dirs]
from collections import Counter
level=Counter()                              # state: (frozenset of points, frozenset of odd points) -> number of chains
for b in start: level[(frozenset(b),frozenset(b))]+=1
N={}; closed2=0; pair=0
for n in (1,2,3):
    nxt=Counter()
    for (P,O),m in level.items():
        for b in {b for p in P for b in bonds(p)}: nxt[(P|set(b),O^set(b))]+=m
    level=nxt; N[n]=sum(len(P)*m for (P,O),m in level.items())
    if n==2:
        cn=Counter()
        for (P,O),m in level.items():
            for u in O:
                for v in O:
                    if u!=v: cn[v-u+10**6]+=m
        pair=max(cn.values())
    if n==3: closed2=sum(len(P)**2*m for (P,O),m in level.items() if not O); assert all(len(O)%2==0 for P,O in level)
print('chain counts',N,'closed weight',closed2,'pair',pair)
def Nn(n):
    if n in N: return arb(N[n])
    r=arb(3*(n+2))
    for j in range(1,n+1): r*=5*j+6
    return r
# ---- lattice integral: closed walks from the Bessel generating function  sum W_{2n} x^{2n}/(2n)! = I_0(2x)^3
J=80; b=[fmpq(0)]*(J+1)
for k in range(J//2+1):
    f=fmpq(1)
    for i in range(1,k+1): f/=i*i
    b[2*k]=f
def mul(a,c): return [sum((a[i]*c[j-i] for i in range(j+1)),fmpq(0)) for j in range(J+1)]
g3=mul(mul(b,b),b); W=[]; f=fmpq(1)
for j in range(J+1): W.append(g3[j]*f); f*=j+1
BETA=arb('0.25273100985866300')+arb(0,'1e-16')
def ubar(theta):
    c0=1-6*c1; M=[c0*c0,2*c0*c1,c1*c1]+[arb(0)]*J; den=1-theta*M[0]; h=[]
    for j in range(J+1): h.append((M[j]+(theta*M[1]*h[j-1] if j else 0)+(theta*M[2]*h[j-2] if j>1 else 0))/den)
    H=1/(1-theta); acc=arb(0); sub=arb(0)
    for j in range(J+1): acc+=h[j]*arb(6)**j; sub+=(H-acc)/arb(6)**(j+1)*arb(W[j])
    return H*BETA-sub
# ---- star: largest eigenvalue over all patterns of weights in {0,1}
def star(om,nu):
    om=float(up(om)); nu=float(up(nu)); sz=np.diag([.5,-.5]); sp=np.array([[0,1.],[0,0]]); best=0
    for a in range(7):
        for bb in range(7-a):
            for c in range(7-a-bb):
                n=a+bb+c; H=np.zeros((2**(n+1),)*2); e=lambda m,i:np.kron(np.kron(np.eye(2**i),m),np.eye(2**(n-i)))
                for i in range(n):
                    if i<a+bb: H+=om/2*(e(sp,0)@e(sp.T,i+1)+e(sp.T,0)@e(sp,i+1))
                    if i<a or i>=a+bb: H-=nu*e(sz,0)@e(sz,i+1)
                best=max(best,np.linalg.eigvalsh(H)[-1])
    return arb(best*(1+1e-9))
# ---- sorted exponential
d0=t['d'][0]; qq=12*lam*t['Im']; assert qq<arb('0.2'); dn=[t['d'][n]*lam**n for n in range(13)]
def ser(u,w):                                # 2 lam sum_n w(n) delta_n lam^n u^(n+1), tail with delta_n<=delta_0 (n+1)(12 I)^n, geometric
    r=sum((w(n)*dn[n]*u**(n+1) for n in range(13)),arb(0)); x=qq*u; assert x<arb('0.6')
    n=13; tail=d0*u*w(n)*(n+1)*x**n/(1-x*arb(15*15)/arb(14*14)); return 2*lam*(r+tail)
A=lambda u:ser(u,lambda n:1); B1=lambda u:ser(u,lambda n:n+1)-2*lam*d0*u; B0=lambda u:ser(u,lambda n:n+1)
D=A(arb(1))/2; vs=up(48*D/t['kaplo'])
def Phi(v,u):                                # verifies a trial P by one step (super-solution), so no iteration has to be trusted
    k1=2*lam*d0*v; F=lambda P:v*(v*B1(arb(1))).exp()*B1(u*k1.exp()*(1+P)); P=arb(0)
    for _ in range(60): P=up(F(P))
    P=up(P*arb('1.000001')); assert F(P)<P or F(P)<=P; return up((k1.exp()-1)*u+P)
w=arb('0.1').exp(); rq=arb(1)
for _ in range(60): rq=up(1/(1-Phi(vs,w*rq)/rq))
rq=up(rq*arb('1.000001')); assert 1/(1-Phi(vs,w*rq)/rq)<rq
ce=up(1/(1-vs*B0(w)/w*10)); f=Phi(vs,w); S2=up((ser(w*(1+f),lambda n:1)-ser(w,lambda n:1)*(1-arb('1e-20')))/vs); u=w*rq
P=max(up(A(2*u*(1+Phi(vs,2*u)))/2),up(Phi(2*vs,u)/(2*vs)),key=float); Esl=ce*(S2+P*P)/2; e=up(24*Esl/t['kaplo']); z=arb((t['z0']/(1+e)).lower())
# ---- dressed frame
y=t['y']; Hb=lambda n:up(Nn(n)*12*(2*y)**n/fac(n)*lam**(n+1)); H={n:Hb(n) for n in range(1,30)}; assert Hb(30)<arb('1e-30')
SH=lambda a:sum((H[n] for n in range(a,30)),arb('1e-29')); hs=2*SH(1); ns=t['ns']; eo=t['eo']; ge=t['ge']
Po=arb(54).sqrt()*ns*lam**2; Pe=(15*t['nsE']**2+36*t['nE']**2).sqrt()*lam**2; h3=SH(2)
def ok(ro,re):                               # super-solution test of the two linear inequalities
    r=ro+re
    return 2*(6*lam*t['tauP']*r+72*lam*re+Po+5*H[1]*r+h3)<ro*(eo-hs) and 2*(72*lam*ro+Pe+5*H[1]*r+h3)<re*(ge-hs)
ro=re=arb(0)
for _ in range(400):
    r=ro+re; ro,re=up(2*(6*lam*t['tauP']*r+72*lam*re+Po+5*H[1]*r+h3)/(eo-hs)),up(2*(72*lam*ro+Pe+5*H[1]*r+h3)/(ge-hs))
ro*=arb('1.00001'); re*=arb('1.00001'); assert ok(ro,re); r=ro+re; r2=ro*ro+re*re
F=lambda x:2*(lam*(120*(x+ro)+max(24*(x+ro),12*arb(2).sqrt()*re,key=float))+2*ns*lam**2+2*H[1]*(ro+2*r)+pair*lam**3*6*(2*y)**2+4*H[2]*r+2*SH(3))/(2*eo-2*hs)
x=ro
for _ in range(400): x=up(F(x))
x=up(x*arb('1.00001')); assert F(x)<x; roo=x
# ---- balance
c0=1-6*c1; m2=c0*c0+6*c1*c1; X=6*th*s*m2; g=s*c0*c1; al=t['al']; om=s*c0*c0-2*z*c0*c1; assert om>0 and c0>6*c1 and c1>=0
nu=4*g+2*al*s*c0*c0+24*z*th*s*(c0*c1)**2; n=12; us=[ubar(th*k/n) for k in range(n+1)]; integral=th/n*(sum(us,arb(0))-(us[0]+us[n])/2)
v=(1+X).sqrt(); L={}
L['main']=z*c0*c0*(1-r2)*(1+X).log()/X*th/2-z*integral/(8*s)-th*star(om,nu)-6*th*s*c1*c1*star(arb(1),2*al)
L['second']=-3*th*s*m2*(v-1)/(v*(v+1))-72*g*g*th*th*(1+4*z*c0*c1*th)-al*th*(6*g+arb('1.5')*X*s*m2)
Y2=2*(1-(1-th).sqrt()); sig=t['kaplo']/2; dl=[t['d'][k]/sig*lam**k for k in range(13)]
def rho(N):
    r=dl[N]
    for k in range(N):
        c=arb(1)
        for j in range(k+1,N+1): c*=5*j+1
        r+=(t['n0'] if k==0 else dl[k])*c*(2*y*lam)**(N-k)/fac(N-k)
    return r
p=2*max(qq,12*y*lam,key=float); tail=d0/sig*196*p**13/(1-p*arb(225)/196)
L['pp']=-z*Y2/arb(2).sqrt()*(lam**2*t['d2pp']/sig+dl[1]*2*y*lam+3*t['n0']*(2*y*lam)**2+sum((rho(N) for N in range(4,13)),arb(0))+tail)
L['q']=-z*Y2*(((t['cLE']*re)**2+(t['cO']*ro)**2+(t['cR']*re)**2).sqrt()*(1+m2/2)+r*sum((rho(N)*(arb(2*N+2).sqrt()+2*m2*arb(N+1)**arb('1.5')) for N in (1,2,3)),arb(0)))
G=2*th*s*m2/(lam**2*t['J0lo'])
L['dist']=-G*(576*lam*(arb(2).sqrt()*roo*re+ro*ro)+225*ns*lam**2*roo+lam**2*re*(51*t['ne']+9*t['nee'])+18*H[1]*r2+8*H[2]*(2*ro+4*r2)+4*closed2*(2*y)**3*lam**4+10*H[3]*(2*ro+5*r2)+12*H[4]*(2*ro+6*r2)+sum((2*(k+2)*H[k] for k in range(5,30)),arb('1e-27')))
a=sum(L.values(),arb(0)); print('zeta >= %s  e <= %s  r_o,r_e,r_oo <= %.4e %.4e %.4e'%(z.str(8),e.str(5),float(ro),float(re),float(roo))); print({k:round(float(v),7) for k,v in L.items()})
C=z*(-(1-th).log())/(8*s); print('finite size: C = %.3f ; coefficient of the volume correction = %.4f'%(float(C)*5.5703,float(C)))
D5=(3*arb.pi()/16*(1+2*(arb(10)**5/arb.pi().sqrt()).log())+3*arb.pi().sqrt()/8+arb(1)/16)/arb(10)**5     # delta_L at L = 1e5; it decreases in L
at=a-C*D5; print('a_0 >= %.7f ; at L = 1e5: %.7f ; additive constant <= %.4f'%(float(a.lower()),float(at.lower()),float((C*arb('5.571')).upper())))
if at>claim and C*arb('5.571')<arb('0.5'): print('RESULT lambda = %s U : a >= %s proved'%(sys.argv[2],sys.argv[6])); sys.exit(0)
print('REFUSED: a = %s is not reached'%sys.argv[6]); print('RESULT refused'); sys.exit(1)
