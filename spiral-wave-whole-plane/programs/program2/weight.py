"""Weight of the second program: W=1 for r<=1, (log W)' = min(.03 (r-1), l60) up to r=60, then l(r)=(log Wc)'-1/(2r) with Wc^-2 = int_0^1 s^(p-1) exp(-2 kappa r s) ds: W>=1, increasing."""
import numpy as np
KA, PW, RA = .08, 24, 60.
_x, _w = np.polynomial.legendre.leggauss(80); _s, _w = (_x+1)/2, _w/2
def I(k, r): return float((_s**k*np.exp(-2*KA*r*_s))@_w)
def ell_inf(r): return KA*I(PW, r)/I(PW-1, r)-1/(2*r)
L60 = ell_inf(RA)
def ell(r): return 0. if r <= 1 else (min(.03*(r-1), L60) if r <= RA else ell_inf(r))
def logW(r):
    f = lambda q: 0. if q <= 1 else (.015*(q-1)**2 if .03*(q-1) <= L60 else .5*L60**2/.03+L60*(q-1-L60/.03))
    if r <= RA: return f(r)
    lc = lambda q: -.5*np.log(I(PW-1, q))-.5*np.log(q); return f(RA)+lc(r)-lc(RA)
W = lambda r: float(np.exp(logW(r)))
if __name__ == "__main__": print("l60 %.4f W(60) %.2f W(100) %.1f W(120) %.1f  l(100) %.4f  slope from W %.4f" % (L60, W(60), W(100), W(120), ell(100.), (logW(100.01)-logW(99.99))/.02))
