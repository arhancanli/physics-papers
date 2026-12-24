"""Test of Section 9: exact 1-4C(tau) on 3 sites against the term with one crossing loop of two vertices, J^2/2 times the integral of
|G(t1-t2)G(t2-t1)| over t1 in (0,tau) and t2 outside; the difference must be of the order J."""
import numpy as np
def ferm(M):
    a=[]; Z=np.diag([1.,-1.]); s=np.array([[0,1.],[0,0]]); I=np.eye(2)
    for i in range(M):
        x=np.eye(1)
        for j in range(M): x=np.kron(x, Z if j<i else (s if j==i else I))
        a.append(x)
    return a
def exact(n,t0,J,b,tau,EF=0.):
    a=ferm(2*n); D=4**n; H=np.zeros((D,D)); 
    for sp in (0,1):
        for j in range(n-1):
            c=a[sp*n+j];d=a[sp*n+j+1]; H-=(t0 if j==0 else 1.)*(c.T@d+d.T@c)
        for j in range(n): H-=EF*a[sp*n+j].T@a[sp*n+j]
    u,d=a[0],a[n]; sz=.5*(u.T@u-d.T@d); sp_=u.T@d
    Sz=np.diag([.5,-.5]);Sp=np.array([[0,1.],[0,0]])
    HH=np.kron(np.eye(2),H)+J*(np.kron(Sz,sz)+.5*(np.kron(Sp,sp_.T)+np.kron(Sp.T,sp_)))
    w,v=np.linalg.eigh(HH); w-=w[0]; A=v.T@np.kron(Sz,np.eye(D))@v
    return 4*(np.exp(-(b-tau)*w)[:,None]*A*np.exp(-tau*w)[None]*A.T).sum()/np.exp(-b*w).sum()
def oneloop(n,t0,b,tau,EF=0.,M=1200):
    h=np.diag([-EF]*n).astype(float)
    for j in range(n-1): h[j,j+1]=h[j+1,j]=-(t0 if j==0 else 1.)
    w,v=np.linalg.eigh(h);c=v[0]**2
    g=lambda t:(c[:,None]*np.exp(-np.outer(w,t))/(1+np.exp(-b*w))[:,None]).sum(0)      # <a(t)a*>
    gm=lambda t:(c[:,None]*np.exp(np.outer(w,t))/(1+np.exp(b*w))[:,None]).sum(0)       # <a*(t)a>
    t=(np.arange(M)+.5)*b/M; K=g(t)*gm(t)                                              # <a(t)a*><a*(t)a>
    # weight of lag t: measure of start points with exactly one of the two vertices in (0,tau)
    m=min(tau,b-tau); L=2*np.minimum(np.minimum(t,b-t),m)
    return .25*(K*L).sum()*b/M      # 1/4: every pair is counted twice, and |G G| has the factor 1/2
for n,t0,b,tau,EF in [(3,2**.5,6.,2.,0.),(3,1.,9.,4.5,0.),(3,1.,6.,3.,.4)]:
    c=oneloop(n,t0,b,tau,EF)
    x=[(J,(1-exact(n,t0,J,b,tau,EF))/J**2) for J in (0.2,0.05,0.0125,-0.0125)]
    print("n=%d t0=%.2f b=%g tau=%g EF=%.1f: one loop %.5f ; exact (1-4C)/J^2 at J="%(n,t0,b,tau,EF,c)," ".join("%g: %.5f"%y for y in x)); assert abs(.5*(x[2][1]+x[3][1])-c)<1e-3*(1+c)
print("RESULT OK")
