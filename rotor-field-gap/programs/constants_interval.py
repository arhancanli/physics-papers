# Conditions (6.6), (6.10), (6.11) of the proof of Theorem 1.3 and (5.8)-(5.10) of the proof of Theorem 1.2 in interval arithmetic (mpmath.iv).
# Exit status 0 only if all hold.  With the word control: the same conditions at couplings that are too weak; then the output is REFUSED and the exit status 1.
import sys; CONTROL='control' in sys.argv[1:]
from mpmath import iv, mpf
iv.dps=30
I=lambda x: iv.mpf(str(x)); E=iv.exp; L=iv.log; pi=iv.pi
def up(x): return x.b
ok=True
def say(name,cond,*v):
    global ok; ok&=bool(cond); print(name,'OK' if cond else 'FAIL',*[iv.nstr(x,8) if hasattr(x,'b') else x for x in v])
def condA(name,M,lam,us,s_list,mu,a,C,kap,rN,sl):
    """M,lam: lower ends; us = bound for u*s; s_list=(smallest s); rN = lower bound of s*lam/M; sl = upper bound of s/lam."""
    M,lam,us,s,mu,a,C,kap,rN,sl=map(I,(M,lam,us,s_list,mu,a,C,kap,rN,sl)); u=us/s
    say(name+' k', up(kap**2*(1+24*u)+kap*(1+4*u)/(2*lam))<=1)
    tau=C/lam                                   # largest value of tau = C/lambda
    G=E(a)*(1+a/3)**2
    # sM = upper bound of s/M, set by the caller
    sM=condA.sM
    RM=1/(2*pi**2*sM)                           # Cauchy radius for plaquettes (>= this)
    say(name+' R_Y>1',RM.a>1,RM)
    say(name+' 2/s<=1', up(2/s)<=1)
    eYA=E(I(1))/(RM-1)
    RX=1/(36*us); say(name+' R_X',RX.a>1 and up(24*u*RX)<=1)
    eXA=E(I(1))/(RX-1)
    eNA=E(-pi**2*rN+2*pi**2*sM)
    # ln beta = (s - ln cosh(kap s))/2 <= (s(1-kap)+ln2)/2 ; tau*ln beta <= (C*sl*(1-kap)+tau*ln2)/2
    tb=(C*sl*(1-kap)+tau*L(I(2)))/2
    f=lambda x,k: E((1-tau)*L(x)+k*tb)
    eY=f(eYA,4)*E(tau*L(I(2))); eX=f(eXA,6)*E(tau*L(I(2))); eN=f(eNA,4)
    th=(E(kap*s)-E(-kap*s))/(E(kap*s)+E(-kap*s))
    eD=2*E(-C*kap*th+C*sl*(kap*(1+4*u)+1)/2+12*tb)
    Z=I(0)
    for _ in range(40):
        g=G*(1+Z); Z=iv.mpf(up(4*(eY+eN)*g**5+2*eX*g**6+13*eD*g**17))
    Z=iv.mpf(up(Z*(1+mpf('1e-12')))+mpf('1e-25')); g=G*(1+Z)
    say(name+' Z',up(4*(eY+eN)*g**5+2*eX*g**6+13*eD*g**17)<=Z.a,Z)
    q=E(-s*(1-5/(8*lam)))
    r=E(mu)*(q*G+Z)*3/a
    say(name+' KP',up(r)<1,r,'eY',eY,'eX',eX,'eN',eN)
if CONTROL:          # e^2 J >= 4e5 only (all other numbers as in range (i))
    condA.sM=I('6.2')/I('4e5'); condA('control','4e5','8e4','3.1e-6','6.2','1.55','0.15','100','0.999',str(6.2/5),'0.0000776')
    print('REFUSED' if not ok else 'NOT REFUSED'); raise SystemExit(0 if ok else 1)
# range (i): e^2J>=2e6, e^3 sqrt J<=5, U<=5e-7 e^2 : s=6.2, gap>= m/4
condA.sM=I('6.2')/I('2e6'); condA('range (i)','2e6','4e5','3.1e-6','6.2','1.55','0.15','100','0.999',str(6.2/5),'0.0000156')
# range (ii): e^2J>=1e8, e^3 sqrt J<=5, U<=1e-8 e^2: s=8.2, gap>=m/2
condA.sM=I('8.2')/I('1e8'); condA('range (ii)','1e8','2e7','8.2e-8','8.2','4.1','0.2','100','0.999','1.64','0.00000042')
# range (iii): e<=1/2, e^2J>=1e6, sqrt J/e>=3e5, s=max(5,1.2 e^3 sqrt J), U<=1e-7 e^2/s, gap>=m/s
# s/M <= max(5/1e6, 1.2/3e5); s*lam/M>=1.2; s/lam <= max(5/3e5, 1.2/16)
condA.sM=I('5e-6'); condA('range (iii)','1e6','3e5','1e-7','5','1','0.2','100','0.999','1.2','0.075')
# Theorem 1.2: a=.3, sigma=3.5, J*=U'/1300
a=I('0.3'); sig=I('3.5'); Js=1/I(1300); G=E(a)*(1+a/3)**2; q=E(-sig); eb=E(sig*Js)-1; Z=I('0.05')
for _ in range(60): Z=iv.mpf(up(6*eb*(G*(1+Z))**2))
Z=iv.mpf(up(Z)*(1+mpf('1e-12')))
say('Theorem 1.2: item',up(6*eb*(G*(1+Z))**2)<=Z.a,Z); say('Theorem 1.2: KP',up(q*G+Z)<=(a/3).a,(q*G+Z)*3/a)
x=E(I('0.5'))*1300/I(10000); say('Theorem 1.2: x<=.4',up(x)<=mpf('0.4'),x)
C1=a/(2*sig)*4*256*x**4; say('Theorem 1.2: C1<=0.1',up(C1)<=mpf('0.1'),C1)
say('Theorem 1.2: gap<=1.06 kappa',up(1/iv.sqrt(1-C1))<=mpf('1.06')); say('Theorem 1.2: <=5/N',up(iv.mpf('1.06')*iv.sqrt(2)*pi)<=5)
print('RESULT constants_interval','PASS' if ok else 'FAIL')
raise SystemExit(0 if ok else 1)
