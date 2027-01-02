# Lemma 2: the norms of the bond kernels with a pair source, as matrices on words with four kinds of static letters (1,1),(1,2),(2,1),(2,2); lam = 1, h = lam * u.
import itertools
from math import comb
from common import *
def setup(N,th):
    st=[m for m in itertools.product(range(N+1),repeat=4) if sum(m)<=N and sum(m)%2==0]; ix={m:i for i,m in enumerate(st)}; A=np.zeros((len(st),)*2)
    mm=np.array([[np.cos(th),-np.sin(th)],[-np.sin(th),-np.cos(th)]])          # real, symmetric, square 1: the two halves of Re(conj(zeta)(a11-i a12)(a21-i a22))
    for m,i in ix.items():
        for a in (0,1):
            for b in (0,1):
                if m[a] and m[2+b]:
                    l=list(m); v=np.sqrt(l[a]*l[2+b]); l[a]-=1; l[2+b]-=1; A[ix[tuple(l)],i]+=mm[a,b]*v
    return A,np.array([sum(m) for m in st])
def ex(A,h,k):                                                                 # e^{hA}; A lowers the length by two, so the series ends
    E=np.eye(len(A)); T=E
    for j in range(1,k+1): T=T@A*(h/j); E=E+T
    return E
nrm=lambda X: np.linalg.norm(X,2)
for N in (6,10):
    A,n=setup(N,.7); e0=(n==0)*1.
    com=A@A.T-A.T@A; low=n<=N-2; check(abs(com-np.diag(2.+n))[np.ix_(low,low)].max()<1e-12 and abs((A.T@e0)@(A.T@e0)-2)<1e-12,"N=%d: [A,A*] = 2 + number of letters, |A* empty|^2 = 2"%N)
    for u in (.05,.1,.2):
        lp=np.sqrt(1+u*u); L=ex(A,u,N//2); Lm=ex(A,-u,N//2); k=.5*L.T@Lm+.5*np.outer(L.T@e0,Lm.T@e0)
        g=lambda lam:(.5*lam**n+.5*e0)**-.5
        x=nrm(g(lp)[:,None]*k*g(lp)[None,:]); y=nrm(g(1.)[:,None]*k*g(1.)[None,:])
        check(x<=1+2*u*u*(1+1.5*u*u),"(a) N=%d u=%.2f: (norm-1)/u^2 = %.4f, claimed 2 + O(u)"%(N,u,(x-1)/u**2))
        if N==10 and u==.1: check(y>1+2.8*u*u,"control, must fail: hop not raised, (norm-1)/u^2 = %.3f"%((y-1)/u**2))
        c=1/np.sqrt(1-u*u)                                                     # tanh(theta) = u
        def X(a): return .5*c**-2*L.T@np.diag(c**-(1.*n))@Lm+.5*(1-a*u*u)*np.outer(L.T@e0,Lm.T@e0)
        z=[nrm(g(1.)[:,None]*X(a)*g(1.)[None,:])-1 for a in (3.,1.)]
        check(z[0]<=3*u**3,"(b) N=%d u=%.2f: norm-1 = %.1e, claimed O(u^3)"%(N,u,z[0]))
        if N==10 and u==.1: check(z[1]>.3*u*u,"control, must fail: 1 in the place of 3 for an empty bond, (norm-1)/u^2 = %.3f"%(z[1]/u**2))
end()
