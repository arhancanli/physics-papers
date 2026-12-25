"""Program B (needs python-flint and mpmath), written separately from program A.  Same trial modes as program A.
Kernels: trapezoidal sums over the rapidity, written as a product of two matrices, in multiple precision; no Bessel functions.
Probabilities: the generating function of the Gaussian state (its matrix elements between states with at most one quantum on each side).
usage: modes_b.py x,lo,hi,c,sigma,nodes,digits ...      or: modes_b.py test   (generating function against a direct sum over Fock states)"""
import sys, resource
from flint import arb, arb_mat, ctx
from mpmath import mp, mpf, matrix, sqrt, det, nstr, eye, factorial
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > 3e8*(1 if sys.platform == 'darwin' else 1e-3): sys.exit('memory limit')
def wick(idx, uv):
    if not idx: return mpf(1)
    return sum(uv[idx[0]][idx[k]]*wick(idx[1:k]+idx[k+1:], uv) for k in range(1, len(idx)))
class Gauss:
    """centred Gaussian state: N = <c_i^* c_j>, M = <c_i c_j>, real symmetric"""
    def __init__(s, N, M):
        n = s.n = N.rows; S = matrix(2*n, 2*n)
        for i in range(n):
            for j in range(n):
                S[i, j] = S[n+i, n+j] = N[i, j]+(1 if i == j else 0); S[i, n+j] = S[n+i, j] = M[i, j]
        T = S**-1; s.p0 = 1/sqrt(det(S)); s.A = matrix(2*n, 2*n)
        for i in range(2*n):
            for j in range(2*n): s.A[i, j] = (1 if (i+n) % (2*n) == j else 0)-T[(i+n) % (2*n), j]
    def P(s, vecs):
        """probability of a product of projections onto (sum v_i |1_i> + c|0>), one for every party, normalised"""
        n = s.n; ops = []
        for v, c in vecs: ops += [([*v]+[mpf(0)]*n, c), ([mpf(0)]*n+[*v], c)]
        k = len(ops); uv = [[sum(p*s.A[i, j]*q for i, p in enumerate(ops[a][0]) if p for j, q in enumerate(ops[b][0]) if q) for b in range(k)] for a in range(k)]
        t = mpf(0)
        for m in range(1 << k):
            idx = [a for a in range(k) if m >> a & 1]; pr = mpf(1)
            for a in range(k):
                if not m >> a & 1: pr *= ops[a][1]
            if len(idx) % 2 == 0 and pr: t += pr*wick(idx, uv)
        for v, c in vecs: t /= sum(x*x for x in v)+c*c
        return s.p0*t
def chsh(G, n, C, D):
    """G = commutator form, n = <b^*(X_i) b(X_j)>, C = <alpha(Y_i) b(X_j)>, D = <alpha^*(Y_i) b(X_j)>; returns the probabilities and V"""
    a = sqrt(G[0, 0]); c = G[0, 1]/a; d = sqrt(G[1, 1]-c*c); Li = matrix([[1/a, 0], [-c/(a*d), 1/d]]); f = lambda m: Li*m*Li.T
    n, C, D = f(n), f(C), f(D); N, M = matrix(4, 4), matrix(4, 4)
    for i in range(2):
        for j in range(2): N[i, j] = N[2+i, 2+j] = n[i, j]; N[i, 2+j] = N[2+j, i] = D[i, j]; M[i, 2+j] = M[2+j, i] = C[i, j]
    st = Gauss(N, M); z = mpf(0); r = sqrt(c*c+d*d); w = (c/r, d/r); c22 = sum(w[i]*C[i, j]*w[j] for i in range(2) for j in range(2))
    A1, B1 = ((mpf(1), z, z, z), z), ((z, z, mpf(1), z), z); s = sqrt(abs(c22)); A2, B2 = ((*w, z, z), s), ((z, z, *w), -s if c22 > 0 else s)
    pa = Gauss(n, matrix(2, 2)).P([((mpf(1), z), z)]); p11, p12, p21, p22 = st.P([A1, B1]), st.P([A1, B2]), st.P([A2, B1]), st.P([A2, B2])
    return dict(V=p11+p12+p21-p22-2*pa, pa=pa, r11=p11/pa, loss=1-p12/pa, r22=p22/pa)
def num(x): return mpf(x.mid().str(mp.dps, radius=False))
def run(x, lo, hi, c, sig, n, dps):
    dps, n = int(dps), int(n); ctx.dps = dps+20; mp.dps = dps; X, lo, hi, c, sig = [arb(q) for q in (x, lo, hi, c, sig)]; pi = arb.pi(); R = range(n)
    nodes = [arb.legendre_p_root(n, i, weight=True) for i in R]; ks = [((lo+hi)/2+(hi-lo)/2*z).mid() for z, w in nodes]; ws = [((hi-lo)/2*w).mid() for z, w in nodes]
    step = arb(4)/dps; T = []; t = 0                       # step small enough for the double exponential decay
    while True:
        e = (-X*(step*t).cosh()).exp()
        if e < arb(10)**(-dps): break
        T.append((step*t, (e*step*(arb(1)/2 if t == 0 else 1)).sqrt())); t += 1
    cc, ss = arb_mat(n, n), arb_mat(n, n)
    for q in range(0, len(T), 25):
        co = arb_mat([[((k*u).cos()*w).mid() for u, w in T[q:q+25]] for k in ks]); si = arb_mat([[((k*u).sin()*w).mid() for u, w in T[q:q+25]] for k in ks])
        cc += co*co.transpose(); ss += si*si.transpose(); guard()
    h = [(-pi*k/2).exp() for k in ks]
    KC = [[h[i]*h[j]*(cc[i, j]+ss[i, j])/pi for j in R] for i in R]; KD = [[h[i]*h[j]*(cc[i, j]-ss[i, j])/pi for j in R] for i in R]
    ap = lambda K, u: [sum((K[i][j]*ws[j]*u[j] for j in R), arb(0)).mid() for i in R]; ip = lambda u, v: sum((ws[i]*u[i]*v[i] for i in R), arb(0)).mid()
    x1 = [(-(k-c)**2/(2*sig*sig)).exp().mid() for k in ks]; V = [x1, ap(KC, x1)]; V = [[(q/ip(u, u).sqrt()).mid() for q in u] for u in V]
    low = [[u[i]*(-2*pi*ks[i]).exp() for i in R] for u in V]; CV = [ap(KC, u) for u in V]; DV = [ap(KD, u) for u in V]
    g = lambda f: matrix([[num(f(i, j)) for j in range(2)] for i in range(2)])
    nm = g(lambda i, j: ip(V[i], low[j])); G = g(lambda i, j: ip(V[i], V[j]))-nm; C = g(lambda i, j: ip(V[i], CV[j])); D = g(lambda i, j: ip(V[i], DV[j]))
    eta = 1-num(ip(CV[0], CV[0]))/nm[0, 0]; r = chsh(G, nm, C, D); f = lambda q: nstr(q, 6)
    print(f"B x={f(num(X))} window=[{f(num(lo))},{f(num(hi))}] kappa={f(C[0, 0]**2/nm[0, 0]/G[0, 0])} eta={f(eta)} P(a1)={f(r['pa'])} P11/P={f(r['r11'])} loss={f(r['loss'])} P22/P={f(r['r22'])} "
          f"V/P={f(r['V']/r['pa'])} V={f(r['V'])}", flush=True); guard()
def test():
    """pure five-mode state exp(1/2 z B z)|0>, last mode traced out: generating function against the direct sum over the occupation of the last mode"""
    import random
    mp.dps = 30; random.seed(5); n = 5; B = matrix(n, n)
    for i in range(n):
        for j in range(i, n): B[i, j] = B[j, i] = mpf(random.uniform(-.16, .16))
    I = eye(n); R = (I-B*B)**-1; st = Gauss((B*B*R)[:4, :4], (B*R)[:4, :4]); vA, vB, sA, sB = (mpf('.6'), mpf('.8'), 0, 0), (0, 0, mpf('.28'), mpf('.96')), mpf('.3'), mpf('-.2')
    p = st.P([(vA, sA), (vB, sB)]); la = sum(vA[i]*B[i, 4] for i in range(4)); lb = sum(vB[i]*B[i, 4] for i in range(4)); ab = sum(vA[i]*B[i, j]*vB[j] for i in range(4) for j in range(4))
    e = lambda k: (B[4, 4]/2)**(k//2)/factorial(k//2) if k >= 0 and k % 2 == 0 else mpf(0)
    q = sqrt(det(I-B*B))*sum(factorial(k)*((ab+sA*sB)*e(k)+(sA*lb+sB*la)*e(k-1)+la*lb*e(k-2))**2 for k in range(60))/((1+sA**2)*(1+sB**2))
    print('B test: generating function', nstr(p, 15), 'direct sum', nstr(q, 15), 'agree to 1e-25:', abs(p-q) < mpf(10)**-25)
if __name__ == '__main__':
    for s in sys.argv[1:]: test() if s == 'test' else run(*s.split(','))
