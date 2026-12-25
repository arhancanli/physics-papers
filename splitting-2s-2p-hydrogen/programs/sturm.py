# Dipole function P(k) = <phi| p.(h-E+k)^{-1} p |phi> of the n = 2 states of hydrogen by a Sturmian (Laguerre) series with closed overlaps
# (atomic units, no grid); Bethe logarithms and the width of 2p. Used by multipole_sum.py.
import numpy as np
from numpy.polynomial.legendre import leggauss
def moments(l, kap, N):
    a = 2*l+1; q = 2*kap; p = kap+0.5; t = (p-q)/p; n = np.arange(N)
    lg = np.cumsum(np.concatenate([[np.sum(np.log(np.arange(1, a+1)))], np.log((n[1:]+a)/n[1:])]))
    P = np.sign(t)**n*np.exp(0.5*lg+n*np.log(abs(t)+1e-300))/p**(a+1)
    u = q/p**2; d1 = (a+1)/p-n*u/t
    d1p = -(a+1)/p**2+n*q*(2*p-q)/(p*(p-q))**2
    return P*q**(l+1), d1, d1**2-d1p
def PP(k, E, ch):
    kap = np.sqrt(2*(k-E)); N = int(60+40*max(kap, 1/kap)); s = 0
    for l, fac, co in ch:
        P, d1, d2 = moments(l, kap, N); a = P*(co[0]+co[1]*d1+co[2]*d2)
        s += fac*np.sum(a*a/((np.arange(N)+l+1)*kap-1))
    return s
c2 = 1/(2*np.sqrt(2)); c3 = 1/(2*np.sqrt(6))
ch2s = [(1, 1., (-2*c2, .5*c2, 0))]; ch2p = [(0, 1/3, (0, 3*c3, -.5*c3)), (2, 2/3, (-.5*c3, 0, 0))]
E = -0.125
r = np.linspace(0, 80, 400001)
g0 = (3-r/2)*c3*np.exp(-r/2); M = np.trapezoid(2*np.exp(-r)*g0*r**2, r); r1 = M*M/3      # residue of the line 2p -> 1s at k = 3/8
def integral(ch, K, pole, npt=48):                    # int_0^K (1/4 - k P(k)) dk, principal value
    t, g = leggauss(npt); ed = [0, .02, .1, .25, .33, .42, .5, .7, 1]; x = 1.
    while x < K*.999: x = min(2*x, K); ed.append(x)
    s = 0
    for a, b in zip(ed[:-1], ed[1:]):
        k = (b-a)/2*t+(a+b)/2
        v = np.array([.25-kk*PP(kk, E, ch)+(pole*kk/(kk-.375) if pole else 0) for kk in k]); s += (b-a)/2*(g@v)
    if pole: s -= pole*(K+.375*np.log((K-.375)/.375))
    return s
if __name__ == "__main__":
    w = 4/3*0.375*r1; print("width of 2p / alpha^5 = %.7f   (2/3)^8 = %.7f" % (w, (2/3)**8)); ok = abs(w-(2/3)**8) < 1e-6
    Ks = [2.**j for j in range(8, 17)]
    for nm, ch, pole, A, known in (("2s", ch2s, 0, .25, 2.8117699), ("2p", ch2p, r1, 0., -0.0300167)):
        I = np.array([integral(ch, K, pole) for K in Ks]); X = np.array([[1, K**-.5, K**-1., K**-1.5, K**-1.*np.log(K), K**-2.] for K in Ks])
        b = np.linalg.lstsq(X, A*np.log(Ks)-I, rcond=None)[0][0]/.25+(np.log(2) if A else 0)
        print("Bethe logarithm %s = %.7f   literature %.7f" % (nm, b, known)); ok = ok and abs(b-known) < 1e-5
    print("RESULT ok" if ok else "RESULT fail")
