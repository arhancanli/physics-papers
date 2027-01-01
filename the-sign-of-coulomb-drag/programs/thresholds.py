# Table of the paper, energy-shell program: how much asymmetry reverses the second-order drag on n1=-n2. Floating point. half gap 5 meV, m=.033, 4 nm, kappa 4, tau const.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from energy_shell import *
U=.005; ns=(.05,.2,.4,.8); R=lambda al:(1+al)/(1-al); bad=0
def crit(fn,a,b):
    if fn(b)>0: return float('nan')
    for _ in range(9): m=(a+b)/2; a,b=(a,m) if fn(m)<0 else (m,b)
    return (a+b)/2
lo=9
for TK in (70,120,215):
    T=TK*kB
    for n in (.05,.3,.8):
        for A,B,nb in ((Layer(U),Layer(U),-n),(Layer(U),Layer(0.),-n),(Layer(U),Layer(.02),-n),(Layer(U),Layer(U,m=.06),-n),(Layer(U),Layer(.02,m=.06),-4*n),(Layer(U),Layer(U,p=-1),-n)): lo=min(lo,drag(A,n*.01,B,nb*.01,T),-drag(A,n*.01,B,-nb*.01,T))
print(('ok   ' if lo>0 else 'FAIL ')+f"unequal gaps, masses, densities, tau(k) of the two layers: smallest normalised drag {lo:.3f} (1 = mirror pair)",flush=True); bad+=lo<=0
for TK in (70,120,215):
    T=TK*kB
    cm=[R(crit(lambda al: drag(Layer(U,al),n*.01,Layer(U,al),-n*.01,T),0.,.6)) for n in ns]; ct=[crit(lambda r: drag(Layer(U,th=r),n*.01,Layer(U,th=r),-n*.01,T),1.,40.) for n in ns]
    w=[crit(lambda x: -drag(Layer(U,al),x*.01,Layer(U,al),-x*.01,T),.001,2.) for al in (.0476,.1304,.2308)]
    g=np.linspace(0,4,25); q,ww=grid(T); G=np.array([Gam(Layer(U),x*.01,T,q,ww) if x>0 else 0*q for x in g]); K=kern(q,ww,T)*Umat(Layer(U),.002,Layer(U),-.002,T,q)**2
    def Gi(x): i=np.clip(np.searchsorted(g,abs(x))-1,0,len(g)-2); t=(abs(x)-g[i])/(g[1]-g[0]); return np.sign(x)*((1-t)*G[i]+t*G[i+1])
    z,zw=np.polynomial.hermite_e.hermegauss(15); pud=lambda n,s: -sum(b*(K*Gi(n+s*a)*Gi(-n+s*a)).sum() for a,b in zip(z,zw))
    cp=[crit(lambda s: pud(n,s),0.,1.) for n in ns]; f=lambda v: " ".join(f"{x:.2f}" for x in v)
    print(f"{TK} K, n={ns}: m_h/m_e {f(cm)} | tau_h/tau_e {f(ct)} | rms of equal puddles {f(cp)} | reversed below n for m_h/m_e 1.1, 1.3, 1.6: "+" ".join(f"{x:.3f}" for x in w),flush=True); bad+=not cm[0]<4
peak(); raise SystemExit(1 if bad else 0)
