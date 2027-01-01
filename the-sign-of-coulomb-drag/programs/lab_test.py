# The matrix test with layers that are not quite equal and with noise; density puddles (local average).
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from hist_drag import *
al=lambda r:(r-1)/(r+1); x=np.array([-.8,-.4,-.2,-.1,-.05,.05,.1,.2,.4,.8]); T=120*kB; K=.47; qe,we=edges(K,T); q=(qe[1:]+qe[:-1])/2; hh={}
print("(1) -R(n_i,n_j), n = +-(.05,.1,.2,.4,.8) 1e12, 120 K, diagonal = 1, symmetric part: smallest eigenvalue")
def get(key):
    if key not in hh: u,r,m=key; l=L('b2',u=u,al=al(r),m=m,K=K); mu=[l.mu(n*.01,T) for n in x]; hh[key]=(l,mu,l.hist(mu,T,qe,we))
    return hh[key]
def mat(a,b): (A,ma,ha),(B,mb,hb)=get(a),get(b); return np.array([[(((U2(A,ma[i],B,mb[j],T,qe)/q)[:,None]/np.diff(we))*ha[i]*hb[j]).sum() for j in range(10)] for i in range(10)])
def ev(M): s=(M+M.T)/2; d=np.sqrt(abs(np.diag(s))); return np.linalg.eigvalsh(s/np.outer(d,d))[0]
b=(.005,1.3,.033); M0=mat(b,b); ok(ev(M0)>-1e-9,f"equal layers, m_h/m_e=1.3: {ev(M0):+.1e}")
for name,a,c in (("gaps 5 and 6 meV",b,(.006,1.3,.033)),("masses 10 per cent different",b,(.005,1.3,.0363)),("m_h/m_e 1.2 and 1.4",(.005,1.2,.033),(.005,1.4,.033))): e=ev(mat(a,c)); ok(e>-.01,f"{name}: {e:+.1e}")
e=ev(mat((.005,1/1.3,.033),b)); ok(e<-.1,f"CONTROL m_h/m_e 1/1.3 and 1.3: {e:+.1f}")
r=np.random.default_rng(3)
for s in (.02,.05): E=[ev(M0*(1+s*r.normal(size=M0.shape))) for _ in range(400)]; print(f"  equal layers, {s*100:.0f} per cent noise on every number: median {np.median(E):+.3f}, worst of 400 {min(E):+.3f}")
print("(2) puddles, electron-hole symmetric bands: normalised drag at n1=-n2, 15 per cent below and above the threshold of the table")
z,zw=np.polynomial.hermite_e.hermegauss(21); zw=zw/zw.sum()
for TK,n,s in ((70,.2,.25),(120,.2,.22),(215,.4,.44)):
    T=TK*kB; K=.36*np.sqrt(TK/70); l=L('b2',K=K); qe,we=edges(K,T); q=(qe[1:]+qe[:-1])/2; f=np.linspace(0,2.8,41); mu=[l.mu(v*.01,T) for v in f]; h=l.hist(mu,T,qe,we); W=(U2(l,0.,l,0.,T,qe)/q)[:,None]/np.diff(we)
    def Gi(y): i=min(int(abs(y)/.07),39); t=abs(y)/.07-i; return np.sign(y)*((1-t)*h[i]+t*h[i+1])
    c=(W*Gi(n)**2).sum(); eq=lambda s,g,n2: -sum(w*(W*Gi(n+s*y)*Gi(n2+g*s*y)).sum() for y,w in zip(z,zw))/c; av=lambda m,s: sum(w*Gi(m+s*y) for y,w in zip(z,zw)); v=(eq(.85*s,1,-n),eq(1.15*s,1,-n)); i=-(W*av(n,1.15*s)*av(-n,1.15*s)).sum()/c; lk=eq(1.15*s,-1,n)
    ok(v[0]>0>v[1] and i>0 and lk>0,f"{TK} K, n={n}, rms {s}: equal in both layers {v[0]:+.2f} {v[1]:+.2f}; independent {i:+.2f}; like layers (n,n) with opposite puddles {lk:+.2f} (without puddles -1)")
done()
