# Program 2: electrons in Fock space (Jordan-Wigner matrices), double precision, numpy. Shares no code with minors_exact.py.
# usage: python fock_float.py            all tests, last line RESULT ...
#        python fock_float.py control X  X = flux, neighbour, nonbipartite, repulsion: one hypothesis altered; must end with REFUSED, exit status 3
#        python fock_float.py figure     data of Figure 1
import sys, itertools, resource
import numpy as np
RNG = np.random.default_rng(20261223)
def limit():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 600: print('STOP memory', m); sys.exit(4)
class Fock:
    """2V modes, mode x = (x,up), mode V+x = (x,down). Only sectors (p,q) are ever stored."""
    def __init__(s, V):
        s.V = V; s.sec = {}
        for b in range(1 << 2 * V):
            k = (bin(b & ((1 << V) - 1)).count('1'), bin(b >> V).count('1')); s.sec.setdefault(k, []).append(b)
        s.pos = {k: {b: i for i, b in enumerate(l)} for k, l in s.sec.items()}
        s.hopc = {}
    @staticmethod
    def ann(b, m):                      # annihilate mode m: sign, new word (or 0, None)
        if not b >> m & 1: return 0, None
        return (-1) ** bin(b & ((1 << m) - 1)).count('1'), b ^ (1 << m)
    @staticmethod
    def cre(b, m):
        if b >> m & 1: return 0, None
        return (-1) ** bin(b & ((1 << m) - 1)).count('1'), b | (1 << m)
    def hop(s, k):                      # list (row, col, sign, x, y, spin) of c*_x c_y
        if k not in s.hopc:
            r = []
            for j, b in enumerate(s.sec[k]):
                for sp in (0, 1):
                    for y in range(s.V):
                        s1, b1 = s.ann(b, y + sp * s.V)
                        if s1:
                            for x in range(s.V):
                                s2, b2 = s.cre(b1, x + sp * s.V)
                                if s2: r.append((s.pos[k][b2], j, s1 * s2, x, y, sp))
            s.hopc[k] = np.array(r, dtype=int).reshape(-1, 6)
        return s.hopc[k]
    def occ(s, k):
        l = s.sec[k]; return (np.array([[b >> x & 1 for b in l] for x in range(s.V)], float), np.array([[b >> (x + s.V) & 1 for b in l] for x in range(s.V)], float))
    def H(s, k, Au, Ad, diag):          # diag(nu, nd) -> diagonal of the interaction
        d = len(s.sec[k]); M = np.zeros((d, d), complex); h = s.hop(k)
        if len(h):
            a = np.where(h[:, 5] == 0, Au[h[:, 3], h[:, 4]], Ad[h[:, 3], h[:, 4]]); np.add.at(M, (h[:, 0], h[:, 1]), a * h[:, 2])
        nu, nd = s.occ(k); return M + np.diag(diag(nu, nd))
    def pair_add(s, k, x):              # c*_{x,up} c*_{x,down} : (p,q) -> (p+1,q+1)
        k2 = (k[0] + 1, k[1] + 1); M = np.zeros((len(s.sec[k2]), len(s.sec[k])))
        for j, b in enumerate(s.sec[k]):
            s1, b1 = s.cre(b, x + s.V)
            if s1:
                s2, b2 = s.cre(b1, x)
                if s2: M[s.pos[k2][b2], j] = s1 * s2
        return M
F_ = {}
def fock(V):
    if V not in F_: F_[V] = Fock(V)
    return F_[V]
def low(f, k, Au, Ad, diag): return np.linalg.eigvalsh(f.H(k, Au, Ad, diag))[0]
def attr(U): return lambda nu, nd: -(U @ (nu * nd))
def rand_A(V, cplx):
    A = RNG.normal(size=(V, V)) * RNG.choice([.2, 1, 3]) * (RNG.random((V, V)) < .8)
    if cplx: A = A * np.exp(2j * np.pi * RNG.random((V, V)))
    A = np.triu(A, 1); return A + A.conj().T + np.diag(RNG.normal(size=V) * RNG.choice([0, 1, 4]))
def connected(A): n = len(A); return bool((np.linalg.matrix_power((abs(A) > 1e-3) + np.eye(n), n) > 0).all())
def rand_U(V): return RNG.choice([.3, 1, 3, 10, 40]) * RNG.random(V) * (RNG.random(V) < .85)
def table(f, Au, Ad, diag): return {(p, q): low(f, (p, q), Au, Ad, diag) for p in range(f.V + 1) for q in range(f.V + 1)}
def by_N(V, T): return [min(T[p, N - p] for p in range(V + 1) if 0 <= N - p <= V) for N in range(2 * V + 1)]
def second(E, step=2): return min(E[i - step] + E[i + step] - 2 * E[i] for i in range(step, len(E) - step, 2 if step == 2 else 1))
def conv_defects(V, T):
    """smallest value of: Theorem 1 even N, step 2; even N, step 1; odd-even; E(p,q)>=(E_p+E_q)/2; distance of E(N), N even, from the convex hull"""
    E = by_N(V, T); a = min(E[N + 2] + E[N - 2] - 2 * E[N] for N in range(2, 2 * V - 1, 2)); b = min(E[N + 1] + E[N - 1] - 2 * E[N] for N in range(2, 2 * V, 2))
    o = min(2 * E[N] - E[N - 1] - E[N + 1] for N in range(1, 2 * V, 2)); d = min(2 * T[p, q] - T[p, p] - T[q, q] for p, q in T)
    h = min((E[i] * (j - N) + E[j] * (N - i)) / (j - i) - E[N] for N in range(2, 2 * V, 2) for i in range(N) for j in range(N + 1, 2 * V + 1))
    return np.array([a, b, o, d, h])
def ground(f, M, A, U):
    """ground state of the sector (M,M), phase fixed by a positive overlap with (sum of pair creators)^M |0>"""
    e, v = np.linalg.eigh(f.H((M, M), A, A.conj(), attr(U))); r = np.array([1.0])
    for m in range(M): r = sum(f.pair_add((m, m), x) for x in range(f.V)) @ r
    w = v[:, 0]; o = r @ w; return e, w * abs(o) / o if o else w, abs(o)
def amplitudes(f, A, U, sign=1):
    """worst values over K of the statements on pair amplitudes; None if a ground state is not isolated"""
    V = f.V; G = []
    for M in range(V + 1):
        e, w, o = ground(f, M, A, sign * U)
        if len(e) > 1 and e[1] - e[0] < 1e-6 or o < 1e-9: return None
        G.append(w)
    bad = -9; one = True; ratio = 0; pos = 9
    for K in range(1, V):
        P0 = [f.pair_add((K - 1, K - 1), x) for x in range(V)]; P1 = [f.pair_add((K, K), x) for x in range(V)]
        a = np.array([np.vdot(G[K], P0[x] @ G[K - 1]) for x in range(V)]); b = np.array([np.vdot(G[K + 1], P1[x] @ G[K]) for x in range(V)])
        B = np.array([[np.vdot(G[K + 1], P1[x] @ (P0[y] @ G[K - 1])) for y in range(V)] for x in range(V)])
        im = max(abs(a.imag).max(), abs(b.imag).max(), abs(B.imag).max()); a, b, B = a.real, b.real, B.real; pos = min(pos, a.min(), b.min(), -im)
        bad = max(bad, np.linalg.eigvalsh(B - np.outer(a, b) - np.outer(b, a))[-1])      # Theorem: this matrix is <= 0
        ev = np.linalg.eigvalsh(B); one &= bool(ev[-1] > 0 and ev[-2] < 1e-9)
        for x in range(V):
            for y in range(x): r = (np.sqrt(abs(a[x] * b[y])) + np.sqrt(abs(a[y] * b[x]))) ** 2; ratio = max(ratio, B[x, y] / max(r, 1e-300))
    return bad, one, ratio, pos
def zeros(f, sg):
    """largest relative imaginary part of a zero of z -> F(X+zY) for a state made by random gates; sg=-1: repulsive gates"""
    V = f.V; r = {0: np.array([1.0 + 0j])}
    for M in range(V): r[M + 1] = sum(f.pair_add((M, M), x) for x in range(V)) @ r[M] / (M + 1)
    start = {M: r[M].copy() for M in r}
    for _ in range(int(RNG.integers(1, 5))):
        A = .3 * rand_A(V, RNG.random() < .5); U = 3 * RNG.random(V)
        for M in range(V + 1):
            e, v = np.linalg.eigh(f.H((M, M), A, A.conj(), lambda nu, nd: 0 * nu[0])); w = v @ (np.exp(-e) * (v.conj().T @ r[M])); nu, nd = f.occ((M, M)); r[M] = w * np.exp(sg * (U @ (nu * nd)))
    X = RNG.normal(size=(V, V)) + 1j * RNG.normal(size=(V, V)); X = X + X.conj().T; Y = RNG.normal(size=(V, V)) + 1j * RNG.normal(size=(V, V)); Y = Y @ Y.conj().T + .1 * np.eye(V)
    def val(Z):                         # <0| exp(sum Z_xy c_{y,down} c_{x,up}) |psi>, computed as a pairing with the vector created by the adjoint
        tot = r[0][0]; bra = {0: 1.0}
        for M in range(1, V + 1):
            new = {}
            for b, c in bra.items():
                for x in range(V):
                    for y in range(V):
                        s1, b1 = f.cre(b, y + V)
                        if s1:
                            s2, b2 = f.cre(b1, x)
                            if s2: new[b2] = new.get(b2, 0) + c * s1 * s2 * Z[x, y] / M
            bra = new; tot = tot + sum(c * r[M][f.pos[M, M][b]] for b, c in bra.items())
        return tot
    n = V + 1; t = np.exp(2j * np.pi * np.arange(n) / n); c = np.fft.fft([val(X + z * Y) for z in t]) / n; z = np.roots(c[::-1]); return (z.imag / (1 + abs(z))).max()
def neigh(U, W): return lambda nu, nd: -(U @ (nu * nd)) + sum(W[x, y] * (nu[x] + nd[x]) * (nu[y] + nd[y]) for x in range(len(U)) for y in range(x) if W[x, y])
TETRA = 1j * np.array([[0, 1, 1, 1], [-1, 0, 1, -1], [-1, -1, 0, 1], [-1, 1, -1, 0]]); PENTA = np.array([[[0, 1, -1, -1, 1][(x - y) % 5] for y in range(5)] for x in range(5)], float); PAIR = np.array([[0, -1.], [-1, 0]])
STAR = np.array([[0, -1, -1, -1], [-1, 0, 0, 0], [-1, 0, 0, 0], [-1, 0, 0, 0]], float)
def flux_example(U): return by_N(4, table(fock(4), TETRA, TETRA, attr(U * np.ones(4))))
def hubb_half(f, t, U, h): return {(p, q): low(f, (p, q), t, t, lambda nu, nd: U @ ((nu - .5) * (nd - .5)) - h @ (nu - nd)) for p in range(f.V + 1) for q in range(f.V + 1)}
def spin_line(V, T): return [T[p, V - p] for p in range(V + 1)]              # S_z = p - V/2, one electron per site
def two_sites(U, g): W = np.zeros((2, 2)); W[1, 0] = -g; return by_N(2, table(fock(2), PAIR, PAIR, neigh(U * np.ones(2), W)))
def star(U, w): W = np.zeros((4, 4)); W[1:, 0] = w; return by_N(4, table(fock(4), STAR, STAR, neigh(U * np.ones(4), W)))
def f6(x): return '%.5f' % (round(float(x), 5) + 0.0)
def tab():
    for U in (1, 2, 3): E = flux_example(U); print('TAB flux U=%d E(0)=0 E(2)=%s E(4)=%s second difference %s' % (U, f6(E[2]), f6(E[4]), f6(E[0] + E[4] - 2 * E[2])))
    for U, g in ((4, 1), (0, 3), (20, 1)): E = two_sites(U, g); print('TAB neighbour U=%d g=%d E(2)=%s E(4)=%s second difference %s' % (U, g, f6(E[2]), f6(E[4]), f6(E[0] + E[4] - 2 * E[2])))
    for U in (1, 2, 3): e = spin_line(5, hubb_half(fock(5), PENTA, U * np.ones(5), np.zeros(5))); print('TAB nonbipartite U=%d e(-5/2)=%s e(-3/2)=%s e(-1/2)=%s second difference %s' % (U, f6(e[0]), f6(e[1]), f6(e[2]), f6(e[0] + e[2] - 2 * e[1])))
    for U, w in ((20, 0), (20, 1), (4, 1)): E = star(U, w); print('TAB star U=%d w=%d E(2)=%s E(4)=%s E(6)=%s second difference %s' % (U, w, f6(E[2]), f6(E[4]), f6(E[6]), f6(E[2] + E[6] - 2 * E[4])))
def rand_bip(V):
    side = RNG.permutation([0] * (V // 2) + [1] * (V - V // 2)) if RNG.random() < .7 else np.array([0] + [1] * (V - 1)); t = rand_A(V, True); return t * (side[:, None] != side[None, :])
def refuse(ok, txt):
    if ok: print('REFUSED: ' + txt); sys.exit(3)
    print('no violation found: ' + txt); sys.exit(0)
def control(k):
    if k == 'flux':
        w = min(conv_defects(3 + i % 2, table(fock(3 + i % 2), A, A, attr(rand_U(3 + i % 2))))[0] for i in range(60) for A in [rand_A(3 + i % 2, True)]); E = flux_example(2)
        refuse(E[0] + E[4] < 2 * E[2] - .1, 'the same complex hopping for both spins: four sites, U=2: E(0)+E(4)-2E(2) = %.6f; 60 random models: minimum %.6f' % (E[0] + E[4] - 2 * E[2], w))
    if k == 'neighbour':
        def one(V):
            W = np.tril(RNG.random((V, V)), -1) * RNG.choice([-3, 3]); A = rand_A(V, False); return conv_defects(V, table(fock(V), A, A, neigh(rand_U(V), W)))[0]
        l = [one(3) for _ in range(60)]; E = two_sites(4, 1); refuse(min(l) < -.1 and E[4] < 2 * E[2] - 1, 'interaction between neighbours: two sites, U=4, g=1: %.6f; 60 random models: minimum %.6f, violated in %d' % (E[4] - 2 * E[2], min(l), sum(x < -1e-6 for x in l)))
    if k == 'nonbipartite':
        e = spin_line(5, hubb_half(fock(5), PENTA, 2 * np.ones(5), np.zeros(5))); refuse(e[0] + e[2] < 2 * e[1] - .1, 'repulsion on a graph that is not bipartite: five sites, U=2: e(-5/2)+e(-1/2)-2e(-3/2) = %.6f' % (e[0] + e[2] - 2 * e[1]))
    if k == 'repulsion':
        r = [x for x in (amplitudes(fock(3), rand_A(3, False), 3 * RNG.random(3) + .1, -1) for _ in range(60)) if x]; z = max(zeros(fock(3), -1) for _ in range(40))
        refuse(max(x[0] for x in r) > .01 and z > .01, 'on-site repulsion: largest eigenvalue of the form in Theorem 9: %.3f (must be <= 0); imaginary part of a zero: %.3f (must be <= 0)' % (max(x[0] for x in r), z))
    print('unknown control'); sys.exit(5)
def figure():
    for nm, E in (('flux U=3', flux_example(3)), ('real U=3', by_N(4, table(fock(4), -np.ones((4, 4)) + np.eye(4), -np.ones((4, 4)) + np.eye(4), attr(3 * np.ones(4)))))): print(nm, np.round(E, 4))
    A = np.array([[0, -1, 0, 0, -1, 0], [-1, 0, -1, 0, 0, 0], [0, -1, 0, -1, 0, 0], [0, 0, -1, 0, -1, 0], [-1, 0, 0, -1, 0, -1], [0, 0, 0, 0, -1, 0]], float) + np.diag([.5, -.3, .2, -.6, .1, .4]); print('graph with 6 sites, U=2', np.round(by_N(6, table(fock(6), A, A, attr(2 * np.ones(6)))), 4))
    print('pentagon U=3', np.round(spin_line(5, hubb_half(fock(5), PENTA, 3 * np.ones(5), np.zeros(5))), 4))
if __name__ == '__main__':
    if len(sys.argv) > 2 and sys.argv[1] == 'control': control(sys.argv[2])
    if len(sys.argv) > 1 and sys.argv[1] == 'figure': figure(); sys.exit(0)
    bad = []
    def chk(name, ok, txt): print(('ok   ' if ok else 'BAD  ') + name + ': ' + txt); (None if ok else bad.append(name))
    for nm, cplx, n in (('real hopping', False, 400), ('hopping A for up, conj(A) for down', True, 200)):
        D = []
        for i in range(n):
            V = [2, 3, 4, 3, 4, 5 if i % 24 == 5 else 4][i % 6]; A = rand_A(V, cplx); D.append(conv_defects(V, table(fock(V), A, A.conj(), attr(rand_U(V)))))
        D = np.array(D).min(0); chk('Theorem 1, ' + nm, D.min() > -1e-9, '%d models, 2 to 5 sites; smallest values: E(N+2)+E(N-2)-2E(N) %.1e, step one %.1e, odd-even %.1e, E(p,q) %.1e, convex hull %.1e' % ((n,) + tuple(D + 0.0)))
    limit(); w = []; w2 = []
    for i in range(120):
        V = [3, 4, 4][i % 3]; f = fock(V); T = hubb_half(f, rand_bip(V), rand_U(V), RNG.normal(size=V) * RNG.choice([0, 1, 3])); e = spin_line(V, T); w.append(second(e, 1))
        m = [(T[p, q], p - q, p + q) for p, q in T]; w2.append(min(max(min((E - e[k] - s * (d - 2 * k + V)) for E, d, N in m) for s in [x for j in range(V) for x in [(e[j + 1] - e[j]) / 2]]) for k in range(1, V)))
    chk('Theorem 2, repulsion on bipartite graphs with flux and fields', min(w) > -1e-9 and min(w2) > -1e-9, '120 models; smallest e(m+1)+e(m-1)-2e(m) %.1e; supporting field for all electron numbers %.1e' % (min(w), min(w2)))
    R = []; tries = 0
    while len(R) < 150:
        V = [2, 3, 4][tries % 3]; tries += 1; A = rand_A(V, tries % 4 == 0)
        if not connected(A): continue
        r = amplitudes(fock(V), A, rand_U(V) + .05)
        if r: R.append(r)
    chk('Theorem 9, pair amplitudes', max(r[0] for r in R) < 1e-9 and all(r[1] for r in R) and max(r[2] for r in R) < 1 + 1e-9 and min(r[3] for r in R) > -1e-9, '%d models; largest eigenvalue of the form minus its bound %.1e; exactly one positive eigenvalue: %s; largest ratio in the two-site inequality %.6f' % (len(R), max(r[0] for r in R), all(r[1] for r in R), max(r[2] for r in R)))
    limit(); z = [zeros(fock(3), 1) for _ in range(60)]; chk('Theorem 6, zeros', max(z) < 1e-6, '60 states with 3 sites after random gates; largest relative imaginary part of a zero of F(X+zY) %.1e' % max(z))
    for U in np.linspace(.05, 3.1, 60):
        E = flux_example(U); r = max(x.real for x in np.roots([1, -U, -12, 4 * U])); a = abs(E[2] + r) < 1e-8 and E[4] <= -4 * 3 ** .5 - U + 1e-9 and E[4] < 2 * E[2]
        if not a: bad.append('flux curve U=%g' % U)
    for U in np.linspace(.05, 3, 30):
        e = spin_line(5, hubb_half(fock(5), PENTA, U * np.ones(5), np.zeros(5))); r = max(x.real for x in np.roots([1, -U, -25, 15 * U, 100, -20 * U])); s5 = 5 ** .5
        if not (abs(e[0] + 5 * U / 4) < 1e-9 and abs(e[1] - (-r + U - 5 * U / 4)) < 1e-8 and e[2] <= -4 * s5 - .8 * U + 2 * U - 5 * U / 4 + 1e-9 and e[0] + e[2] < 2 * e[1]): bad.append('five sites U=%g' % U)
    print('ok   curves of the examples: 60 values of U for four sites, 30 for five sites' if not any('U=' in b for b in bad) else 'BAD  curves ' + str(bad[:3]))
    w = 9
    for i in range(300):
        V = [3, 4, 5][i % 3]; f = fock(V); A = rand_A(V, False); U = rand_U(V); e = [low(f, (M, M), A, A, attr(-U)) for M in range(V + 1)]; w = min(w, second(e, 1))
    print('note on-site repulsion, real hopping, not covered by the theorems: 300 models, smallest E(N+2)+E(N-2)-2E(N), N even: %.1e' % w)
    tab(); limit(); print('RESULT ' + ('PASS' if not bad else 'FAIL ' + ', '.join(bad))); sys.exit(1 if bad else 0)
