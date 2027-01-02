# Theorem 3: high temperature. On a ring (M=1, all c=1 or one sign reversed): |d/dphi log Z_c| against the sum over closed lines that wind around the ring; then the sizes at T = 50 t and the limit 43.3 t.
from common import *
def logZ(L,phi,bt,c):
    S=splus(1); sp=[site(S,x,L) for x in range(L)]; H=0
    for x in range(L): h=sp[x]@sp[(x+1)%L].T*(np.exp(1j*phi)*c if x==L-1 else 1); H=H-(h+h.conj().T)
    return np.log(np.exp(-bt*np.linalg.eigvalsh(H)).sum())
def lines(L,bt,kmax=80):                                                      # sum_k 2^-k/k sum_x sum_w |w| (e^{k bt A})_{x,x+wL} on the infinite chain: Bessel functions I_{wL}(2 k bt)
    from math import lgamma,log,exp
    def I(n,x): return sum(exp((2*j+n)*log(x/2)-lgamma(j+1)-lgamma(j+n+1)) for j in range(200))
    return sum(2.**-k/k*L*2*sum(w*I(w*L,2*k*bt) for w in range(1,7)) for k in range(1,kmax))
for L in (4,6):
    for bt in (.05,.15,.3):
        d=max(abs(logZ(L,f+1e-4,bt,c)-logZ(L,f-1e-4,bt,c))/2e-4 for f in np.linspace(.2,3,8) for c in (1,-1)); b=lines(L,bt)
        check(d<=b+1e-8,"ring of %d, t/T=%.2f: largest |d log Z/d phi| = %.2e <= %.2e"%(L,bt,d,b))
bt=1.5; d=max(abs(logZ(4,f+1e-4,bt,1)-logZ(4,f-1e-4,bt,1))/2e-4 for f in np.linspace(.2,3,8)); b2=sum(4*2*np.exp(-4.)*2.**-k/k for k in range(1,9))
check(lines(4,.34)<50 and lines(4,.36,400)>lines(4,.36,200)*3,"the sum over lines diverges above t/T = log(2)/2 = 0.347, as it must")
M=5; q=6*M/50.; m=.9*np.log(np.log(2)/q); rho=np.exp(q*np.exp(m))/2; v=lambda L:2*50*1.5*np.pi*M*q*L**2*np.exp(-m*(L-1))*rho/(1-rho)
check(rho<1 and v(400)<1e-9,"M=5, T=50t: F(phi)-F(0) <= %.1e t for L=200, %.1e t for L=400"%(v(200),v(400)))
check(abs(6*M/np.log(2)-43.28)<.01,"limit 6Mt/log 2 = %.2f t for M=5"%(6*M/np.log(2)))
end()
