"""Tests of the exact inequalities and identities of the paper on small systems.  Floating point; no part of any proof.
usage: python3 tests_small.py            all tests; last line RESULT PASS
       python3 tests_small.py control    five false variants; each must be refuted; last line RESULT CONTROLS REFUTED"""
import itertools, sys
import numpy as np
rng = np.random.default_rng(20261223)
SP = np.array([[0., 1.], [0., 0.]])                       # basis (occupied, empty)
def site(op, x, n):
    r = np.eye(1)
    for i in range(n): r = np.kron(r, op if i == x else np.eye(2))
    return r
def ops(n): return [site(SP, x, n) for x in range(n)]
def number(S): return sum(s @ s.T for s in S).diagonal().round().astype(int)
def ham(S, bonds, A, mu=None, t=None):
    H = np.zeros((len(S[0]),) * 2, complex); t = np.ones(len(bonds)) if t is None else t
    for (x, y), a, c in zip(bonds, A, t):
        T = c * np.exp(1j * a) * S[x] @ S[y].T; H -= T + T.conj().T
    if mu is not None:
        for s, m in zip(S, mu): H -= m * s @ s.T
    return H
def low(H): return np.linalg.eigvalsh(H)[0]
ring = lambda n: (n, [(i, (i + 1) % n) for i in range(n)])
square = (9, [(3*i+j, 3*((i+1) % 3)+j) for i in range(3) for j in range(3)] + [(3*i+j, 3*i+(j+1) % 3) for i in range(3) for j in range(3)])
K4 = (4, list(itertools.combinations(range(4), 2)))
ok = True
def report(name, good, text):
    global ok
    ok &= bool(good); print('%-4s %s: %s' % ('ok' if good else 'BAD', name, text), flush=True)
def two(n):
    s = ops(n); I = np.eye(2 ** n); return [np.kron(x, I) for x in s], [np.kron(I, x) for x in s]
def fold(n, b, A, ph, mu1, mu2):                          # K(A,phi) of the paper; mu1 != mu2 only in a control
    S1, S2 = two(n); K = np.zeros((4 ** n,) * 2, complex)
    for (x, y), a, f in zip(b, A, ph):
        M = np.exp(1j*a) * (np.cos(f) * (S1[x]@S1[y].T + S2[x]@S2[y].T) + 1j*np.sin(f) * (S1[x]@S2[y].T + S2[x]@S1[y].T)); K -= M + M.conj().T
    for x in range(n): K -= mu1[x] * S1[x]@S1[x].T + mu2[x] * S2[x]@S2[x].T
    return K
def multiples(power):
    w = 0; c = 0
    for n, b in (ring(4), ring(5), K4, ring(6), square):
        S = ops(n); num = number(S)
        for _ in range(5 if n < 9 else 1):
            A = rng.uniform(-1, 1, len(b)) * rng.choice([.2, 1, 3])
            for N in (range(1, n) if n < 9 else (2, 3)):
                ix = np.ix_(num == N, num == N); E = lambda a: low(ham(S, b, a)[ix]); e0 = E(0 * A); e1 = E(A) - e0
                for j in (2, 3, 5):
                    c += 1; w = max(w, (E(j * A) - e0) / (j ** power * e1) if e1 > 1e-9 else 0)
    return w, c
def folded(equal):
    lo = 9; c = 0
    for (n, b), rep in ((ring(4), 10), (K4, 10), (ring(5), 2)):
        for _ in range(rep):
            A, ph = rng.uniform(-np.pi, np.pi, (2, len(b))); mu = rng.uniform(-2, 2, n); m2 = mu if equal else -2 * mu
            if not equal: A = 0 * A; ph = rng.uniform(-1, 1, len(b))
            z = np.zeros(len(b)); e = low(ham(ops(n), b, z, mu)) + low(ham(ops(n), b, z, m2)); lo = min(lo, low(fold(n, b, A, ph, mu, m2)) - e); c += 1
    return lo, c
def convex(attraction):
    lo = 9; c = 0
    for n in (4, 5, 6, 7):
        for _ in range(12):
            b = [e for e in itertools.combinations(range(n), 2) if rng.random() < .6]; t = rng.exponential(1, len(b)); S = ops(n); num = number(S); H = ham(S, b, np.zeros(len(b)), t=t).real
            for x, y in b: H -= attraction * (S[x]@S[x].T) @ (S[y]@S[y].T)
            E = [low(H[np.ix_(num == N, num == N)]) for N in range(n + 1)]; lo = min(lo, min(E[i+1] + E[i-1] - 2*E[i] for i in range(1, n))); c += 1
    return lo, c
def modes(shift):                                         # <W^2> = 8 sum_p sin^2(p+theta) a_p c_p in a translation invariant state of two copies
    w = 0
    for n, b in (ring(4), ring(5), ring(6)):
        s = ops(n); num = number(s); th = 2. / n; p = 2 * np.pi * np.arange(n) / n
        for N in range(1, n):
            ix = np.where(num == N)[0]; U = np.linalg.eigh(ham(s, b, np.full(n, th))[np.ix_(ix, ix)])[1]; psi = np.zeros(2 ** n, complex); psi[ix] = U[:, 0]
            G = np.array([[np.vdot(s[x].T @ psi, s[y].T @ psi) for y in range(n)] for x in range(n)])
            a = np.array([sum(G[x, y] * np.exp(-1j * q * (y - x)) for x in range(n) for y in range(n)).real / n for q in p]); c = a + 1 - 2 * N / n
            M = np.outer(psi, psi)
            W = sum(1j * np.exp(1j*th) * (s[x]@M@s[y] + s[y].T@M@s[x].T) - 1j * np.exp(-1j*th) * (s[y]@M@s[x] + s[x].T@M@s[y].T) for x, y in b)
            w = max(w, abs(np.linalg.norm(W) ** 2 - 8 * np.sum(np.sin(p + th + shift) ** 2 * a * c)))
    return w
def star(bound):
    sx = np.array([[0, 1], [1, 0]]) / 2; sy = np.array([[0, -1j], [1j, 0]]) / 2; sz = np.diag([.5, -.5])
    q = lambda o: site(o, 0, 7) @ sum(site(o, i, 7) for i in range(1, 7)); return low(q(sx) + q(sy) + q(sz)) - bound, -low(-2 * (q(sx) + q(sy)))
def products():                                           # <Y(eta)Y(eta')> through two-point functions, two different U(1) invariant states
    n = 4; S = ops(n); num = number(S); Sm = [s.T for s in S]
    def state():
        M = rng.normal(size=(2, 16, 16)); M = M[0] + 1j * M[1]; M = M @ M.conj().T * (num[:, None] == num[None, :]); return M / np.trace(M)
    R1, R2 = state(), state(); k1, k2 = [k - k.T for k in rng.normal(size=(2, n, n))]
    Y = lambda k: [(1j*k[x, y], S[x], Sm[y]) for x in range(n) for y in range(n)] + [(1j*k[x, y], Sm[y], S[x]) for x in range(n) for y in range(n)]
    left = sum(a * b * np.trace(R1 @ p @ r) * np.trace(R2 @ q @ s) for a, p, q in Y(k1) for b, r, s in Y(k2))
    G = lambda R: np.array([[np.trace(R @ S[x] @ Sm[y]) for y in range(n)] for x in range(n)]); C = lambda R: np.array([[np.trace(R @ Sm[y] @ S[x]) for y in range(n)] for x in range(n)])
    r = range(n); right = -sum(k1[x, y] * k2[u, v] * (G(R1)[x, v] * C(R2)[u, y] + G(R2)[x, v] * C(R1)[u, y]) for x in r for y in r for u in r for v in r)
    return abs(left - right)
def gauss():                                              # Lemma 6.2: eta^(p,p') against Gamma(k) kappa~(q), d=1, and the two bounds on the theta function
    w = 0; l = 6.; x = np.arange(-60, 61); r = np.arange(-40, 41); kap = np.where(r == 0, 0, r * np.exp(-abs(r) / 2.))
    for _ in range(40):
        p, k = rng.uniform(-np.pi, np.pi, 2); chi = lambda u: np.exp(-u ** 2 / l ** 2); q = p + k / 2
        d = sum(kk * np.sum(chi(x) * chi(x + rr) * np.exp(1j * (k * x + (p + k) * rr))) for rr, kk in zip(r, kap))
        f = np.sqrt(np.pi * l * l / 2) * np.exp(-(l * k) ** 2 / 8) * np.sum(kap * np.exp(-r ** 2 / (2 * l * l) + 1j * q * r)); w = max(w, abs(d - f))
    u = np.linspace(1e-4, np.pi - 1e-4, 4001); up = []; dn = []
    for l in (4, 8, 16, 32):
        rr = np.arange(-12 * l, 12 * l + 1); D = (rr * np.exp(-1.5 * rr ** 2 / l ** 2)) @ np.sin(np.outer(rr, u)); up.append((D / np.sin(u)).max() / l ** 3); dn.append((D[u < 3 / l] / u[u < 3 / l]).min() / l ** 3)
    return w, up, dn
def feedback(sign):                                       # Lemma 5.2 with one operator: right side minus 2 E_mu, random states with low energy
    worst = 9
    for n, b in (ring(4), K4):
        S1, S2 = two(n); mu = np.full(n, .3); e = 2 * low(ham(ops(n), b, np.zeros(len(b)), mu)); K = fold(n, b, np.zeros(len(b)), np.zeros(len(b)), mu, mu).real; U = np.linalg.eigh(K)[1]
        for _ in range(6):
            f = rng.normal(size=len(b)); B = [S1[x]@S1[y].T + S2[x]@S2[y].T for x, y in b]; X = [1j * (S1[x]@S2[y].T + S2[x]@S1[y].T) for x, y in b]
            W = sum(c * (t + t.conj().T) for c, t in zip(f, X)); Y = W * rng.uniform(.2, 1); v = U[:, :6] @ rng.normal(size=6); v /= np.linalg.norm(v); s = rng.choice([.5, 1, 2]); eps = rng.choice([.05, .2, .5])
            z = np.linspace(-14 - 8*s, 14 + 8*s, 601); dz = z[1] - z[0]; ev, V = np.linalg.eigh(Y); c = V.conj().T @ v; tot = 0
            mean = lambda O, k: np.real(np.vdot(k, O @ k))
            for zz in z[::3]:
                k = V @ ((2*np.pi*s*s) ** -.25 * np.exp(-(zz - ev) ** 2 / (4*s*s)) * c)
                tot += 3 * dz * (mean(K, k) + sum((1 - np.cos(eps*zz*g)) * mean(o + o.T, k) - np.sin(eps*zz*g) * mean(t + t.conj().T, k) for g, o, t in zip(f, B, X)))
            worst = min(worst, sign * (tot - e))
    return worst
def second_order():                                       # (9.1) in exact ground states: best Y, ratio must be <= 1
    w = 0
    for n, b in (ring(4), ring(5), K4):
        S = ops(n); num = number(S); H = ham(S, b, np.zeros(len(b))).real
        for N in range(1, n):
            ix = np.where(num == N)[0]; e, U = np.linalg.eigh(H[np.ix_(ix, ix)]); psi = np.zeros(2 ** n); psi[ix] = U[:, 0]; E, Q = np.linalg.eigh(H); M = np.outer(psi, psi)
            for _ in range(4):
                f = rng.normal(size=len(b)); X = sum(g * 1j * (S[x]@M@S[y] + S[y].T@M@S[x].T - S[y]@M@S[x] - S[x].T@M@S[y].T) for g, (x, y) in zip(f, b))
                Nx = Q.T @ X @ Q; m = np.array([round((q ** 2) @ num) for q in Q.T]); mu = (low(H[np.ix_(num == N+1, num == N+1)]) - low(H[np.ix_(num == N-1, num == N-1)])) / 2
                den = E[:, None] + E[None, :] - mu * (m[:, None] + m[None, :]) - 2 * (e[0] - mu * N); s = np.sum(np.where(den > 1e-9, abs(Nx) ** 2 / np.where(den > 1e-9, den, 1), 0))
                w = max(w, 2 * s / sum(g * g * 4 * psi @ S[x] @ S[y].T @ psi for g, (x, y) in zip(f, b)))
    return w
if __name__ == '__main__':
    if sys.argv[1:] == ['control']:
        good = True
        for name, bad, text in (
            ('Lemma 3.1 with j in the place of j^2', *(lambda r: (r[0] > 1.05, 'largest ratio %.3f' % r[0]))(multiples(1))),
            ('Lemma 4.1 with different fields in the two copies', *(lambda r: (r[0] < -1e-3, 'smallest difference %.3f' % r[0]))(folded(False))),
            ('Lemma 4.2 with attraction 6 between neighbours', *(lambda r: (r[0] < -1e-3, 'smallest second difference %.3f' % r[0]))(convex(6.))),
            ('mode formula with a shifted angle', *(lambda r: (r > 1e-2, 'largest error %.3f' % r))(modes(.1))),
            ('star bound -1.9 in the place of -2', *(lambda r: (r[0] < -1e-3, 'smallest eigenvalue + 1.9 = %.3f' % r[0]))(star(-1.9)))):
            good &= bool(bad); print('%s: %s, %s' % ('refuted' if bad else 'NOT REFUTED', name, text), flush=True)
        print('RESULT CONTROLS REFUTED' if good else 'RESULT FAIL'); sys.exit(0 if good else 1)
    w, c = multiples(2); report('Lemma 3.1', w <= 1 + 1e-8, 'largest ratio (E(jA)-E(0))/(j^2(E(A)-E(0))) = %.4f in %d cases' % (w, c))
    w, c = folded(True); report('Lemma 4.1', w > -1e-9, 'smallest K(A,phi) - 2 E_mu = %.4f in %d cases' % (w, c))
    w, c = convex(0.); report('Lemma 4.2', w > -1e-9, 'smallest second difference of E_N = %.4f on %d random graphs' % (w, c))
    w = feedback(1); report('Lemma 5.2', w > -1e-6, 'smallest energy after measurement and feedback minus 2 E_mu = %.4f' % w)
    w = products(); report('Lemma 6.1', w < 1e-12, 'error of the two-point formula below 1e-12')
    w, up, dn = gauss(); report('Lemma 6.2', w < 1e-6, 'error of the Gaussian formula below 1e-6, d=1, l=6')
    report('Section 8', max(up) < 2 and min(dn) > .1, 'sup |theta\'|/(l^3 |sin u|) = ' + ' '.join('%.3f' % v for v in up) + ', inf |theta\'|/(l^3 u) for lu<3: ' + ' '.join('%.3f' % v for v in dn) + ' (l=4,8,16,32)')
    w = modes(0.); report('Section 7', w < 1e-9, 'error of <W^2> = 8 sum sin^2(p+theta) a c below 1e-9')
    w = second_order(); report('(9.1)', w <= 1 + 1e-9, 'largest ratio in exact ground states, best Y: %.4f' % w)
    w = star(-2.); report('Section 10', abs(w[0]) < 1e-9 and abs(w[1] - 12 ** .5) < 1e-9, 'star: min S_0.J = -2, max of the hopping = sqrt(12)')
    print('RESULT PASS' if ok else 'RESULT FAIL'); sys.exit(0 if ok else 1)
