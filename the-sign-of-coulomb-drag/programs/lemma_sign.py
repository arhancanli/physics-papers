# Lemma 1 cell by cell with the histogram program, controls that must fail, and falling tau v in one or both layers.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hist_drag import *
ns=np.array([.05,.3,1.])*.01
print("(1) cells (q,w) of Gamma.qhat with the wrong sign at n=.05,.3,1 (1e12/cm2), 70 and 215 K: number of wrong cells / filled cells, largest wrong value over largest value")
def t(name,kw,good=True):
    b=f=0; x=0.
    for TK in (70,215):
        T=TK*kB; l=L(**{**kw,'K':kw.get('K',.36)*(1 if TK==70 else 1.5)}); qe,we=edges(l.K,T); h=l.hist([l.mu(n,T) for n in ns],T,qe,we)
        for y in h: m=abs(y).max(); b+=(y<-1e-12*m).sum(); f+=(abs(y)>1e-12*m).sum(); x=max(x,-y.min()/m)
    ok((b==0)==good,f"{'' if good else 'CONTROL '}{name}: {b} / {f}, {x:.1e}")
t("bilayer, half gap 5 meV, tau const",dict(kind='b2')); t("bilayer, no gap, tau ~ 1/k",dict(kind='b2',u=0.,p=1)); t("monolayer, tau const",dict(kind='m1',u=0.,K=.3)); t("monolayer, tau ~ k",dict(kind='m1',u=0.,K=.3,p=-1))
t("monolayer, half gap 20 meV, tau const",dict(kind='m1',u=.02,K=.3)); t("Bernal four bands, half gap 5 meV, gamma4=0",dict(kind='b4')); t("m_h/m_e=1.3",dict(kind='b2',al=.3/2.3),False); t("monolayer, tau ~ 1/k",dict(kind='m1',u=0.,K=.3,p=1),False); t("bilayer, tau ~ 1/k^2.5",dict(kind='b2',u=0.,p=2.5),False)
t("Bernal four bands, gamma4/gamma0=.044, Delta'=22 meV",dict(kind='b4',v4=.044,dl=.022),False)
print("(2) monolayers, tau v ~ k^-p in layer 2 only / in both: smallest normalised drag over n1, -n2 in .02..1 (+ = electron-hole sign)")
nn=[.02,.05,.1,.3,1.]
for p in (0,.5,1.,2.):
    o=[]
    for TK in (70,215):
        T=TK*kB; K=.36*np.sqrt(TK/70); A,B=L('m1',u=0.,K=K,N=150,M=60),L('m1',u=0.,p=p,K=K,N=150,M=60); qe,we=edges(K,T); ma=[A.mu(n*.01,T) for n in nn]; ha,hb,hc=A.hist(ma,T,qe,we),B.hist([-m for m in ma],T,qe,we),B.hist(ma,T,qe,we)
        for X in (ha,hc): o.append(min(D(X[i],hb[j],U2(A,ma[i],B,-ma[j],T,qe),qe,we) for i in range(5) for j in range(5)))
    print(f"  p={p}: 70 K {o[0]:+.2f} / {o[1]:+.2f}; 215 K {o[2]:+.2f} / {o[3]:+.2f}",flush=True)
done()
