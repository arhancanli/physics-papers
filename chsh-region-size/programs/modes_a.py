"""Program A (needs only mpmath).  One space dimension, two wedges at distance r, x = m r.
Two trial modes on each side, given by coefficient functions on a window [lo,hi] of boost frequencies k:
  X1(k) = exp(-(k-c)^2/(2 sigma^2)),  X2 = partner of the mirror image of X1, cut to the window.
Inner products: Gauss-Legendre nodes in k and Macdonald functions K_{i kappa}(x) from mpmath.
Probabilities: Gaussian integrals over the characteristic functions and Wick's rule.
The printed V is (value of the CHSH expression - 1)/2 for the four projections of Section 3 (floating point, many digits).
usage: modes_a.py x,lo,hi,c,sigma,nodes,digits ..."""
import sys, resource
from mpmath import mp, mpf, mpc, matrix, exp, pi, sqrt, besselk, conj, re, nstr, zeros, det, cos
def legendre(n):
    out = []
    for i in range(n):
        z = cos(pi*(i+mpf(3)/4)/(n+mpf(1)/2))
        for _ in range(60):
            p0, p1 = mpf(1), z
            for j in range(2, n+1): p0, p1 = p1, ((2*j-1)*z*p1-(j-1)*p0)/j
            d = n*(z*p1-p0)/(z*z-1); dz = p1/d; z -= dz
            if abs(dz) < mpf(10)**(-mp.dps+8): break
        out.append((z, 2/((1-z*z)*d*d)))
    return out
def prob(N, M, sides, psi):
    """probability of a product of rank-one projections onto c0|0> + c1|1> + c2|2> (one vector for every side)"""
    idx = [q for s in sides for q in s]; n = len(idx); Q = zeros(2*n)
    for p in range(n):
        for q in range(n):
            nn, mm = N[idx[p], idx[q]], M[idx[p], idx[q]]; d = mpf(p == q)
            Q[p, q] = d+nn-mm; Q[n+p, n+q] = d+nn+mm
    cov = (2*Q)**-1; pref = 1/sqrt(det(Q))
    xx = lambda p, q: cov[p, q]-cov[n+p, n+q]; xc = lambda p, q: cov[p, q]+cov[n+p, n+q]
    terms = [(mpc(1), [])]; off = 0
    for s, c in zip(sides, psi):
        left = [(conj(c[0]), [])]+[(-conj(c[1+t]), [(off+t, 0)]) for t in range(2)]
        right = [(c[0], [])]+[(c[1+t], [(off+t, 1)]) for t in range(2)]
        loc = [(l*r, a+b) for l, a in left for r, b in right]+[(abs(c[1])**2+abs(c[2])**2, [])]
        terms = [(t*l, a+b) for t, a in terms for l, b in loc if l != 0]; off += 2
    def wick(v):
        if not v: return mpf(1)
        if len(v) % 2: return mpf(0)
        r = mpf(0)
        for j in range(1, len(v)):
            (p, cp), (q, cq) = v[0], v[j]; r += (xx(p, q) if cp == cq else xc(p, q))*wick(v[1:j]+v[j+1:])
        return r
    nrm = mpf(1)
    for c in psi: nrm *= sum(abs(z)**2 for z in c)
    return re(pref*sum(t*wick(v) for t, v in terms))/nrm
def run(x, lo, hi, c, sig, n, dps):
    mp.dps = int(dps); n = int(n); x, lo, hi, c, sig = map(mpf, (x, lo, hi, c, sig))
    kw = [((lo+hi)/2+(hi-lo)/2*z, (hi-lo)/2*w) for z, w in legendre(n)]; ks = [k for k, _ in kw]; ws = [w for _, w in kw]
    mac = lambda kappa: re(besselk(mpc(0, kappa), x)); h = [exp(-pi*k/2) for k in ks]; R = range(n)
    KC = [[mpf(0)]*n for _ in R]; KD = [[mpf(0)]*n for _ in R]
    for i in R:
        for j in range(i, n):
            KC[i][j] = KC[j][i] = h[i]*h[j]*mac(ks[i]-ks[j])/pi       # <alpha b>, kernel at difference of frequencies
            KD[i][j] = KD[j][i] = h[i]*h[j]*mac(ks[i]+ks[j])/pi       # <alpha^* b>, kernel at sum of frequencies
    ap = lambda K, u: [mp.fsum(K[i][j]*ws[j]*u[j] for j in R) for i in R]
    ip = lambda u, v: mp.fsum(ws[i]*u[i]*v[i] for i in R)
    X1 = [exp(-(k-c)**2/(2*sig**2)) for k in ks]; X2 = ap(KC, X1)
    X = []
    for u in (X1, X2): z = sqrt(ip(u, u)); X.append([q/z for q in u])
    low = [[u[i]*exp(-2*pi*ks[i]) for i in R] for u in X]
    two = lambda f: matrix([[f(i, j) for j in range(2)] for i in range(2)])
    D = two(lambda i, j: ip(X[i], low[j])); G = two(lambda i, j: ip(X[i], X[j]))-D
    CX = [ap(KC, u) for u in X]; DX = [ap(KD, u) for u in X]
    C = two(lambda i, j: ip(X[i], CX[j])); H = two(lambda i, j: ip(X[i], DX[j]))
    eta = 1-ip(CX[0], CX[0])/D[0, 0]; kap = C[0, 0]**2/(D[0, 0]*G[0, 0])
    L = mp.cholesky((G+G.T)/2); Li = L**-1; f = lambda A: Li*A*Li.T; NB, CC, HH = f(D), f(C), f(H)
    N, M = zeros(4), zeros(4)
    for i in range(2):
        for j in range(2):
            N[i, j] = N[2+i, 2+j] = NB[i, j]; N[i, 2+j] = HH[i, j]; N[2+j, i] = HH[i, j]; M[i, 2+j] = M[2+j, i] = CC[i, j]
    nr = sqrt(G[1, 1]); C22 = C[1, 1]/G[1, 1]; one = [mpf(0), L[0, 0], L[0, 1]]
    A, B = (0, 1), (2, 3); pa = prob(N, M, [A], [one]); pb = prob(N, M, [B], [one]); p11 = prob(N, M, [A, B], [one, one])
    def value(s):                                          # vacuum parts +s on side A and -s on side B, so that their product is -C22
        w, v = [s, L[1, 0]/nr, L[1, 1]/nr], [-s, L[1, 0]/nr, L[1, 1]/nr]
        p12 = prob(N, M, [A, B], [one, v]); p21 = prob(N, M, [A, B], [w, one]); p22 = prob(N, M, [A, B], [w, v])
        return p11+p12+p21-p22-pa-pb, p12, p22
    V, p12, p22 = value(sqrt(C22)); V0 = value(mpf(0))[0]
    dl = 1/(exp(2*pi*lo)-1); n1 = D[0, 0]/G[0, 0]
    lem = kap*n1-8*sqrt(dl)*n1-2*n1*(sqrt(eta)+mpf('1.08')*dl**mpf('0.25')+sqrt(3*dl))**2-6*dl**mpf('1.5')
    g = lambda z: nstr(z, 6)
    print(f"A x={g(x)} window=[{g(lo)},{g(hi)}] kappa={g(kap)} eta={g(eta)} P(a1)={g(pa)} P11/P={g(p11/pa)} loss={g(1-p12/pa)} P22/P={g(p22/pa)} V/P={g(V/pa)} V={g(V)} "
          f"lemma_bound_holds={V >= lem} control_without_vacuum_part_V/P={g(V0/pa)}", flush=True)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 3e8*(1 if sys.platform == 'darwin' else 1e-3): sys.exit('memory limit')
if __name__ == "__main__":
    for a in sys.argv[1:]: run(*a.split(','))
