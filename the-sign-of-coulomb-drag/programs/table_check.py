# Second program for the table (histogram, no energy shell); four-band Bernal bands; dependence on distance and mass.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hist_drag import *
al=lambda r:(r-1)/(r+1); pair=lambda K,**kw: 2*[L('b2',K=K,**kw)]
def line(l1,l2,n,TK,K,d=4.):
    T=TK*kB; qe,we=edges(K,T); a,b=l1.mu(n*.01,T),l2.mu(-n*.01,T); h1=l1.hist(a,T,qe,we)[0]; h2=l2.hist(b,T,qe,we)[0]; r=[D(h1,h2,U2(l1,a,l2,b,T,qe,x),qe,we) for x in np.atleast_1d(d)]; return r if np.ndim(d) else r[0]
print("(1) 15 per cent below and above the threshold of the table the sign must be + and -")
for what,TK,n,r in (('m',70,.05,2.17),('m',120,.05,1.41),('m',120,.2,3.40),('m',215,.2,1.84),('tau',70,.05,1.42),('tau',120,.2,1.88),('tau',215,.4,1.88)):
    K=.36*np.sqrt(TK/70); v=[line(*(pair(K,al=al(x)) if what=='m' else pair(K,th=x)),n,TK,K) for x in (1+.85*(r-1),1+1.15*(r-1))]; ok(v[0]>0>v[1],f"{what} ratio {r} at {TK} K, n={n}: {v[0]:+.2f} {v[1]:+.2f}")
print("(2) four-band Bernal bands without gamma4 and Delta', half gaps (meV) of the layers: no reversal")
for u1,u2 in ((.005,.005),(.003,.0005),(.001,.02)):
    v=[line(L('b4',u=u1,K=.36*np.sqrt(TK/70)),L('b4',u=u2,K=.36*np.sqrt(TK/70)),n,TK,.36*np.sqrt(TK/70)) for TK in (70,120) for n in (.02,.05,.2,-.02,-.05,-.2)]; ok(min(v)>0,f"{u1*1e3:.1f}, {u2*1e3:.1f}: smallest {min(v):+.3f}")
print("(3) with gamma4/gamma0 and Delta' (meV), equal layers, half gap 5 meV: reversed on n1=-n2 below this |n| (1e12), 70 / 120 / 215 K")
g=np.array([.003,.005,.01,.02,.03,.04,.06,.08,.12,.16,.24])
for v4,dl,d in ((.02,0.,4.),(.044,0.,4.),(.044,.022,4.),(.044,.022,2.),(.044,.022,10.),(.06,.022,4.)):
    o=[]
    for TK in (70,120,215):
        T=TK*kB; K=.36*np.sqrt(TK/70); l=L('b4',v4=v4,dl=dl,K=K); qe,we=edges(K,T); m=[l.mu(x*.01,T) for x in np.r_[g,-g]]; h=l.hist(m,T,qe,we); G=len(g); y=np.array([D(h[i],h[G+i],U2(l,m[i],l,m[G+i],T,qe,d),qe,we) for i in range(G)]); i=np.where(y<0)[0].max(); o.append(g[i]+(g[i+1]-g[i])*y[i]/(y[i]-y[i+1]))
    ok(0<o[0]<o[1]<o[2],f"gamma4/gamma0={v4}, Delta'={dl*1e3:.0f}, distance {d:.0f} nm: "+" / ".join(f"{x:.3f}" for x in o))
print("(4) normalised drag for m_h/m_e=1.3 on n1=-n2=.02, .05 at 120 K for distances 2, 4, 10 nm; masses .033 and .045")
for m in (.033,.045): print(f"  m={m}: "+" | ".join(" ".join(f"{x:+.2f}" for x in line(*pair(.47,al=al(1.3),m=m),n,120,.47,np.array([2.,4.,10.]))) for n in (.02,.05)),flush=True)
done()
