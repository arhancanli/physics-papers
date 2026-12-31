# Floating point checks of single statements of the paper, and the numbers of Table 3 and Figures 2 and 3. Unit t = 1.
import gc, numpy as np
from scipy.optimize import brentq
ok=True
def say(name,cond): global ok; ok&=bool(cond); print(('ok      ' if cond else 'FAIL    ')+name)
def control(name,cond): global ok; ok&=bool(cond); print('CONTROL ('+name+'): '+('refused' if cond else 'ACCEPTED'))
# 1. one colour: -S*S = S.S - nn/4 on sites that are not doubly occupied, and n^2 = n
Z=np.diag([1.,-1]); a=np.array([[0,1.],[0,0]]); I=np.eye(2); f=[]
for q in range(4):
    m=np.eye(1)
    for r in range(4): m=np.kron(m,Z if r<q else a if r==q else I)
    f.append(m)
xu,xd,yu,yd=f; n=lambda u,d:u.T@u+d.T@d; Pr=(np.eye(16)-xu.T@xu@xd.T@xd)@(np.eye(16)-yu.T@yu@yd.T@yd); Sb=(yd@xu-yu@xd)/2**.5; sz=lambda u,d:(u.T@u-d.T@d)/2
SS=sz(xu,xd)@sz(yu,yd)+(xu.T@xd@yd.T@yu+xd.T@xu@yu.T@yd)/2; nn=n(xu,xd)@n(yu,yd); say('N = 1: exchange term is that of the t-J model; n^2 = n',abs(Pr@(-Sb.T@Sb-(SS-nn/4))@Pr).max()<1e-14 and abs(Pr@(n(xu,xd)@n(xu,xd)-n(xu,xd))@Pr).max()<1e-14)
control('n^2 = n without the ban on double occupancy',abs(n(xu,xd)@n(xu,xd)-n(xu,xd)).max()>.1); control('exchange term with the density term of the other sign',abs(Pr@(-Sb.T@Sb-(SS+nn/4))@Pr).max()>.1)
# uniform solution; means over the torus (L) or the midpoint rule
def lc(x): x=np.abs(x); return x+np.log1p(np.exp(-2*x))
class U:
    def __init__(s,J,de,T,n=400,torus=False):
        k=2*np.pi*np.arange(n)/n if torus else np.pi*(np.arange(n)+.5)/n; s.k=k; c1,c2=np.cos(k)[:,None],np.cos(k)[None,:]; s.S=c1+c2; s.G2=(c1-c2)**2; s.P=c1*c2; s.C2=c1*c1+c2*c2-1; s.J,s.de,s.T=J,de,T
        s.mu=s.fmu(0); s.K0=(s.th(s.mu,0)*s.G2).mean(); s.d=0.
        if s.K0>2/J: s.d=brentq(lambda d:(s.th(s.fmu(d),d)*s.G2).mean()-2/J,1e-9,3*J,xtol=1e-13); s.mu=s.fmu(s.d)
        s.t=s.th(s.mu,s.d); s.xi=-2*de*s.S-s.mu; s.kap=-(s.xi*s.t*s.S).mean()/2; s.B=(s.t*s.P).mean(); s.M=(s.t*(s.C2-s.P)).mean(); s.Lam=(s.t*s.G2).mean()
    def E(s,mu,d): return np.sqrt((2*s.de*s.S+mu)**2+4*d*d*s.G2)
    def th(s,mu,d): E=s.E(mu,d); z=E<1e-7*s.T; E[z]=1; r=np.tanh(E/(2*s.T)); r/=E; r[z]=1/(2*s.T); return r
    def fmu(s,d): return brentq(lambda mu:(-(2*s.de*s.S+mu)*s.th(mu,d)).mean()-s.de,-4*s.de-40*s.T,0,xtol=1e-14)
    def rho(s): E=s.E(s.mu,s.d)+1e-13; x=E/(2*s.T); g=np.tanh(x)/E; gp=(1/np.cosh(np.minimum(x,300))**2/(2*s.T)-g)/E; tau=s.de; return (4*tau*s.d**2*s.G2*(4*tau*(1+s.P)+s.mu*s.S)*(-gp/E)).mean()
# 2. Lemma 4.2 (largest eigenvalue of the pair form) and the inequality of Proposition 4.3 on a torus, random fields
def gap(u):
    A2=(u.t*u.C2/1.).mean(); A0=u.t.mean(); q=np.linspace(-np.pi,np.pi,41); c=np.cos(q); h=np.cos(q/2); a=A0+A2*c[:,None]; b=A0+A2*c[None,:]; o=2*u.B*h[:,None]*h[None,:]; return (u.Lam-((a+b)/2+np.sqrt(((a-b)/2)**2+o*o))).min()
def region(z): u=U(*z); return gap(u)>-1e-10 and u.M>0 and u.B<0
say('Lemma 4.2 at five points of the region',all(region(z) for z in ((.3,.19,.02),(.3,.25,.01),(.3,.32,.03),(.4,.28,.02),(.4,.32,.03))))
control('Lemma 4.2 where (C) is false: J/t = .3, doping .05, T/t = .004',gap(U(.3,.05,.004))<-1e-3)
L=6; V=L*L; J=.3; de=.25; T=.01; u=U(J,de,T,L,True); W=8/J; idx=lambda x,y:(x%L)*L+y%L; bonds=[(idx(x,y),idx(x+1-o,y+o),1-2*o) for x in range(L) for y in range(L) for o in (0,1)]; bi,bj,be=np.array(bonds).T; rng=np.random.default_rng(7)
def F(r,D,lin=1):   # right side of (4.4), relative to a constant
    h=np.zeros((V,V)); hop=-np.sqrt(r[bi]*r[bj]); h[bi,bj]=hop; h[bj,bi]=hop; h-=u.mu*np.eye(V); A=np.zeros((V,V),complex); A[bi,bj]=D; A[bj,bi]=D; e=np.linalg.eigvalsh(np.block([[h,A],[A.conj().T,-h]])); return np.trace(h)-T*lc(e/(2*T)).sum()+2/J*(abs(D)**2).sum()+W*((r-de)**2).sum()+lin*4*u.kap*(r-de).sum()
F0=F(np.full(V,de),u.d*be+0j); lo=9
for z in range(150):
    s=10**rng.uniform(-3,0); r=np.clip(de+s*de*rng.normal(size=V)*rng.integers(2),0,1); D=u.d*be*np.exp(1j*rng.uniform(0,6.3))*rng.uniform(0,1.5)+s*J*(rng.normal(size=2*V)+1j*rng.normal(size=2*V))*rng.integers(2)
    if z%5==0: D=np.where((be==1)&((bi//L)%2==0),J*rng.uniform(.1,.6),0)+0j
    lo=min(lo,F(r,D)-F0)
print(f'        torus 6x6: d = {u.d:.4f}, B = {u.B:.3f}, M = {u.M:.3f}, smallest F-F* of 150 random fields: {lo:.2e}'); say('no field lies below the uniform state',lo>-1e-9 and u.B<0 and u.M>0)
control('chemical potential without the shift 4 t kappa',min(F(np.full(V,de+x),u.d*be+0j,0)-F(np.full(V,de),u.d*be+0j,0) for x in (-.02,.02))<-1e-4)
# 3. stiffness: second difference of the free energy with a vector potential against (1.7)
u=U(.3,.2,.02,300); k1=2*np.pi*(np.arange(300)+.5)/300; c2=np.cos(k1)[None,:]
def fA(A): x1=-2*u.de*(np.cos(k1+A)[:,None]+c2)-u.mu; x2=-2*u.de*(np.cos(k1-A)[:,None]+c2)-u.mu; o=(x1-x2)/2; b=np.sqrt(((x1+x2)/2)**2+4*u.d**2*(np.cos(k1)[:,None]-c2)**2); return -T0*(lc((o+b)/(2*T0))+lc((o-b)/(2*T0))).mean()
T0=.02; h=2e-3; num=(fA(h)+fA(-h)-2*fA(0))/h**2; print(f'        stiffness {u.rho():.6f}, second difference {num:.6f}, bound 2 de {2*u.de:.3f}, bound 8 de/pi^2 {8*u.de/np.pi**2:.4f}'); say('stiffness formula',abs(num/u.rho()-1)<1e-4)
# 4. T -> 0 and the nodes
z=U(.3,.2,1e-5,500); r0=2*z.de*z.kap; s1=(U(.3,.2,.002,560).rho()-r0)/.002; sl=-2*np.log(2)/np.pi*z.de/z.d; print(f'        doping .2: rho(0) = {r0:.5f}; (rho(.002)-rho(0))/.002 = {s1:.3f}, law (1.8): {sl:.3f}'); say('linear law at low T',abs(s1/sl-1)<.03)
control('a slope twice as large',abs(s1/(2*sl)-1)>.3)
# 5. table and figures
def Tc(J,de): return brentq(lambda T:U(J,de,T,160 if T>.01 else 420).K0-2/J,2e-3,J/4+1e-3,xtol=1e-6)
print('| J/t | doping | Tc/t | max gap 4d/t at T=0 | rho(0)/t | 8 de/pi^2 | mu/t(0) |')
prev={}
for J,des in ((.3,(.05,.08,.10,.12,.14,.16,.18,.19,.20,.22,.24,.25,.26,.28,.30,.31,.32,.34)),(.4,(.05,.08,.10,.12,.14,.16,.18,.20,.22,.24,.26,.28,.29,.30,.31,.32,.34))):
    for de in des:
        z=U(J,de,1e-5,700); tc=Tc(J,de); print(f'| {J} | {de:.2f} | {tc:.4f} | {4*z.d:.4f} | {2*de*z.kap:.4f} | {8*de/np.pi**2:.4f} | {z.mu:.4f} |'); ok&=tc<prev.get(J,9); prev[J]=tc; del z; gc.collect()
import resource,sys; print('peak memory MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024)))
print('RESULT ok' if ok else 'RESULT FAIL')
