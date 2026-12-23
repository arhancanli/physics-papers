# (1) control at higher T; (2) alternative cost bound (J/2) Tr W0 N(1+tau/s*) (1-(1-4s)^{1/2})/2
import os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),"three_thermal.py")).read().split('for name,bonds in')[0]; exec(src)
from scipy.special import ive,erf
for name,bonds in (("ring4",ring),("torus2x2",tor)):
    for U,T,c in ((6.,3.,5),(12.,4.,4),(12.,8.,5)):
        r=U/2;tau=T; F0,C0=gibbs(bonds,np.zeros(len(bonds)),U,T,c); F0b=gibbs(bonds,np.zeros(len(bonds)),U,T,c-1)[0]
        for k in range(2):
            A=rng.uniform(-np.pi,np.pi,len(bonds))*(.02 if k else 1); FA,C=gibbs(bonds,A,U,T,c); dF=FA-F0; D=lap(bonds,A); l=np.linalg.eigvalsh(D)[0]
            ns=lambda x:(tau+np.sqrt(tau**2+r*x))/x; N=f(D,ns); ss=f(D,lambda x:np.sqrt(tau**2+r*x)); Q=f(D,lambda x:x*ns(x)**2)
            def unpack(p):
                TT=(p[:16]+1j*p[16:32]).reshape(4,4); G=(p[32:48]+1j*p[48:64]).reshape(4,4); return TT,G@G.conj().T+1e-9*np.eye(4)
            for st in range(3):
                Y=np.eye(4)*[.02,.1,.3][st]*l/4+0*D; TT=N@Y; S=N@Y@N; L=np.linalg.cholesky((S+S.conj().T)/2+1e-12*np.eye(4)); p0=np.concatenate([TT.real.ravel(),TT.imag.ravel(),L.real.ravel(),L.imag.ravel()])
                for j,key in ((0,"generic logdet"),(1,"generic trace"),(2,"CONTROL no entropy")):
                    o=minimize(lambda p:-generic(*unpack(p),D,C,U,T,dF)[j],p0,method="L-BFGS-B",options=dict(maxiter=80)); up(key,-o.fun,(name,U,T,k))
        print(name,U,T,c,"change with cut-1 %.1e"%(F0b-F0),flush=True)
# (2) random D (random unitary matrices weights, 5x5), wide range of r,tau
for it in range(20000):
    n=5; G=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)); q,_=np.linalg.qr(G); l=10**rng.uniform(-3,1,n); D=(q*l)@q.conj().T; r=10**rng.uniform(-2,1);tau=10**rng.uniform(-3,1)
    sq=lambda x:np.sqrt(tau**2+r*x); ns=lambda x:(tau+sq(x))/x; ss=f(D,sq); Qh=f(D,lambda x:np.sqrt(x)*ns(x)); w=rng.uniform(0,1,n)**rng.choice([1,6]); W0=np.diag(w).astype(complex)
    if it%2: g,_=np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))); W0=(g*w)@g.conj().T
    Dm=f(D,lambda x:x**-.5); W0/=np.linalg.eigvalsh(Dm@W0@Dm)[-1]; s=rng.uniform(0,.2499); es=1-np.sqrt(1-4*s)
    P=s*Qh@W0@Qh; Yt=ss-f(ss@ss-P,np.sqrt); h=f(D,lambda x:sq(x)/(tau+sq(x))); cost=tr(h@Yt)
    up("random D: cost/paper bound",cost/((1+2*es)*.5*s*tr(W0@f(D,ns)))); up("random D: cost/alternative bound",cost/(.5*tr(W0@f(D,lambda x:ns(x)*(1+tau/sq(x))))*es/2))
for k,v in worst.items(): print("  ",k,v)
print("RESULT thermal2 ok:",worst["generic logdet"][0]<=1 and worst["random D: cost/paper bound"][0]<=1+1e-6 and worst["random D: cost/alternative bound"][0]<=1+1e-6,"control fails as it should:",worst["CONTROL no entropy"][0]>1,"rss %.0f"%mem())
