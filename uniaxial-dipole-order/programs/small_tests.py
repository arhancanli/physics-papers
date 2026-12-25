# Tests in floating point. They are NOT part of the proof; they could have refuted it.
# 1. formula (3.6) for the operator B(kappa) against direct sums over the columns, with couplings summed directly over the heights
# 2. exact sums over all states of small systems: Gaussian domination (Lemma 3.3) and the chessboard estimate (Lemma 3.2)
# 3. static energy of 400 random walls against 2 |gamma| e_0 (Section 4)
import cmath, itertools, math, random, sys
import numpy as np
from flint import arb, ctx
ctx.prec = 192                         # at 53 bits the Bessel function for larger arguments is inaccurate
pi = math.pi
def K0(x): return float(arb(x).bessel_k(0))
class Crystal:
    def __init__(s, typ, c):
        s.typ, s.c = typ, c; h = math.sqrt(3)/2
        s.a1, s.a2, s.tau, s.deg = ((1., 0.), (0., 1.), (.5, .5), 4) if typ == 'bct' else ((1., 0.), (-.5, h), (0., 1/math.sqrt(3)), 3)
        s.l = math.hypot(*s.tau); s.area = abs(s.a1[0]*s.a2[1]-s.a1[1]*s.a2[0])
        s.b1 = (2*pi*s.a2[1]/s.area, -2*pi*s.a2[0]/s.area); s.b2 = (-2*pi*s.a1[1]/s.area, 2*pi*s.a1[0]/s.area)
    def pos(s, i, j, kind): return (i*s.a1[0]+j*s.a2[0]+kind*s.tau[0], i*s.a1[1]+j*s.a2[1]+kind*s.tau[1])
    def direct(s, rho, kind, kappa, N=4000):          # Jbar - J(kappa) and Jbar, sums over the heights
        z = (np.arange(-N, N)+.5)*s.c if kind else np.arange(-N, N+1)*s.c; r2 = z*z+rho*rho
        t = np.zeros(len(z)); m = r2 > 0; t[m] = (2*z[m]**2-rho*rho)/r2[m]**2.5
        end = (N if kind else N+.5)*s.c
        return float((t*(1-np.cos(kappa*z))).sum()) + 2/(s.c*end*end), float(t.sum()) + 2/(s.c*end*end)
    def bessel(s, rho, eps, kappa):                    # J(kappa;v), formula (2.2)
        return -2/s.c*sum(eps**abs(m)*(kappa+2*pi*m/s.c)**2*K0(abs(kappa+2*pi*m/s.c)*rho) for m in range(-7, 8) if abs(kappa+2*pi*m/s.c) > 1e-12)
    def symbol(s, kappa, q):
        psi = kappa*s.c/2; M = np.zeros((2, 2), complex)
        for i in range(-7, 8):
            for j in range(-7, 8):
                K = (i*s.b1[0]+j*s.b2[0], i*s.b1[1]+j*s.b2[1]); Q = math.hypot(q[0]+K[0], q[1]+K[1]); ph = cmath.exp(1j*(K[0]*s.tau[0]+K[1]*s.tau[1]))
                for sg in (1, -1):
                    lam = 2*pi/s.area*Q*math.sin(psi)**2/(math.sinh(Q*s.c/2)*(math.cosh(Q*s.c/2)-sg*math.cos(psi))); e = np.array([1, sg*ph])/math.sqrt(2); M += lam*np.outer(e, e.conj())
        return M
ok = True
for typ, c, kappa, q in (('bct', 1., 2.9, (.7, .4)), ('bct', math.sqrt(2), 2.1, (2., 2.9)), ('hex', .506, 5.5, (1., -.8)), ('hex', 1.2, 2.5, (3., .3))):
    s = Crystal(typ, c); M = np.zeros((2, 2), complex); f = 1-math.cos(kappa*c/2)
    for i in range(-9, 10):
        for j in range(-9, 10):
            for kind in (0, 1):
                x, y = s.pos(i, j, kind); rho = math.hypot(x, y)
                if rho > 7.5: continue
                b, jb = s.direct(rho, kind, kappa)
                if kind == 0 and rho < 1e-9: M[0, 0] += b; M[1, 1] += b; continue
                w = (b-(f*jb if kind else 0))*cmath.exp(1j*(q[0]*x+q[1]*y))
                if kind: M[0, 1] += w; M[1, 0] += w.conjugate()
                else: M[0, 0] += w.real; M[1, 1] += w.real
    d = abs(M-s.symbol(kappa, q)).max(); good = d < 2e-3; ok &= good; print('formula (3.6) %s c/a=%.3f: largest difference %.1e, size %.2f  %s' % (typ, c, d, abs(M).max(), good))

def exact(typ, c, cols, M, T):
    s = Crystal(typ, c); P = len(cols); kap = [2*pi*k/(M*c) for k in range(M)]; kap = [k if k <= pi/c+1e-12 else k-2*pi/c for k in kap]
    big = [(i, j, k) for i in range(-6, 7) for j in range(-6, 7) for k in (0, 1)]
    def disp(a, b): p, r = s.pos(*a), s.pos(*b); return math.hypot(p[0]-r[0], p[1]-r[1])
    Jk = np.zeros((M, P, P)); Bk = np.zeros((M, P, P)); field = np.zeros(P)
    own = lambda z: sum(2/abs(z+n*M*c)**3 for n in range(-400, 401) if abs(z+n*M*c) > 1e-9)
    for a in range(P):
        for b in range(P):
            eps = 1 if cols[a][2] == cols[b][2] else -1
            for n, k in enumerate(kap):
                if a == b: Jk[n, a, a] = sum(own(c*m)*math.cos(k*c*m) for m in range(M))
                else: Jk[n, a, b] = s.bessel(disp(cols[a], cols[b]), eps, k)
            Bk[:, a, b] = Jk[0, a, b]-Jk[:, a, b]-((1-np.cos(np.array(kap)*c/2))*Jk[0, a, b] if eps < 0 else 0)
        field[a] = sum(s.bessel(disp(cols[a], b), 1 if b[2] == cols[a][2] else -1, 0.) for b in big if b not in cols)
    z = np.array([[c*(m+.5*cols[a][2]) for m in range(M)] for a in range(P)])
    S = np.array(list(itertools.product((1, -1), repeat=P*M)), dtype=float).reshape(-1, P, M)
    F = np.array([[(S[:, a, :]*np.exp(-1j*k*z[a])).sum(1)/math.sqrt(M) for a in range(P)] for k in kap])       # kappa, column, state
    E = -.5*np.einsum('kas,kab,kbs->s', F.conj(), Jk, F).real - (field[None, :]*S.sum(2)).sum(1)
    w = np.exp(-(E-E.min())/T); w /= w.sum(); worst = 0.
    for n, k in enumerate(kap):
        if abs(k) > 1e-9:
            C = np.einsum('as,bs,s->ab', F[n].conj(), F[n], w); L = np.linalg.cholesky(Bk[n]); worst = max(worst, np.linalg.eigvalsh(L.T@C@L)[-1]/T)
    # chessboard: for every sign pattern of the slab (layers 0,1), P(slab) <= P(all slabs)^(1/2M)
    slab = S[:, :, 0]; gap = 9.
    for pat in itertools.product((1, -1), repeat=P):
        p1 = w[(slab == pat).all(1)].sum(); p2 = w[(S == np.array(pat)[None, :, None]).all((1, 2))].sum()
        if p1 > 1e-290 and p2 > 1e-290: gap = min(gap, math.log(p2)/(2*M)-math.log(p1))
    return worst, gap
for typ, c, cols, M in (('bct', 1., [(0, 0, 0), (0, 0, 1), (1, 0, 0)], 4), ('bct', math.sqrt(2), [(0, 0, 0), (0, 0, 1), (1, 1, 0), (1, 0, 0)], 3), ('hex', .506, [(0, 0, 0), (0, 0, 1), (1, 1, 0)], 4), ('hex', 1.2, [(0, 0, 0), (0, 0, 1), (0, -1, 1)], 4)):
    for T in (1., 4., 15., 60.):
        a, b = exact(typ, c, cols, M, T); good = a <= 1+1e-9 and b >= -1e-9; ok &= good
        print('exact %s c/a=%.3f, %d columns x %d, T=%4.1f: largest C B/T %.4f (allowed 1), chessboard margin %.4f (allowed 0)  %s' % (typ, c, len(cols), M, T, a, b, good))
random.seed(7)
for typ, c, e0 in (('bct', 1., .712448), ('bct', math.sqrt(2), .399114), ('hex', .506, .4235)):
    s = Crystal(typ, c); J = {}; worst = 9.
    def nb(p): i, j, k = p; return [(i, j, 1-k)]+[(i+a, j+b, 1-k) for a, b in (((-1, 0), (0, -1), (-1, -1)) if typ == 'bct' else ((0, 1), (1, 1)))] if k == 0 else [(i, j, 0)]+[(i+a, j+b, 0) for a, b in (((1, 0), (0, 1), (1, 1)) if typ == 'bct' else ((0, -1), (-1, -1)))]
    def jb(p, q):
        key = (q[0]-p[0], q[1]-p[1], p[2], q[2])
        if key not in J: x, y = s.pos(*q); u, v = s.pos(*p); J[key] = s.bessel(math.hypot(x-u, y-v), 1 if p[2] == q[2] else -1, 0.)
        return J[key]
    if typ == 'hex': nb0 = nb; nb = lambda p: [q for q in [(p[0]+a, p[1]+b, 1-p[2]) for a in (-1, 0, 1) for b in (-1, 0, 1)] if abs(math.dist(s.pos(*p), s.pos(*q))-s.l) < 1e-9]
    assert len(nb((0, 0, 0))) == s.deg == len(nb((0, 0, 1)))
    for t in range(400):
        A = {(0, 0, 0)}
        for _ in range(random.randint(0, 40)): A.add(random.choice(nb(random.choice(sorted(A)))))
        cut = sum(q not in A for p in A for q in nb(p))
        E = 2*sum(jb(p, (p[0]+i, p[1]+j, k)) for p in A for i in range(-4, 5) for j in range(-4, 5) for k in (0, 1) if (p[0]+i, p[1]+j, k) not in A)
        worst = min(worst, E/(2*cut))
    good = worst >= e0-1e-6; ok &= good; print('walls %s c/a=%.3f: smallest energy/(2|gamma|) %.4f >= e_0 = %.4f  %s' % (typ, c, worst, e0, good))
print('RESULT tests', 'PASSED' if ok else 'FAILED')
