# Test program 2 (floating point, no proof), written separately from ring_laws.py: operators are Kronecker products on the full space.
#  A  exchange of an interval between two systems: U(H+H')U = H + H' + K_a + K_b, and exchange turns K into -K        (Section 3)
#  B  energy of a vector against its two mirrored vectors, and <F Theta(F)> >= 0 in the ring ground state              (Section 6)
#  C  gap >= 2(1-s^2)/n for couplings 1 -+ s, and E(b) >= E(0) with fields on these rings                             (Section 2)
#  D  inserting a ring of m sites into an open chain of N sites gives the open chain of N+m sites                       (Section 8)
# Controls that must fail: A with one cut term missing, B for excited states, C with the bound 4.2/n.
import sys, resource
import numpy as np, scipy.sparse as sp
rng = np.random.default_rng(20261224); bad = []
def test(name, ok, info=''):
    print('%-74s %s %s' % (name, 'ok ' if ok else 'BAD', info), flush=True)
    if not ok: bad.append(name)
def spin(S2):
    d = S2 + 1; m = S2 / 2 - np.arange(d); up = np.diag(np.sqrt(S2 / 2 * (S2 / 2 + 1) - m[1:] * (m[1:] + 1)), 1)
    return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m).astype(complex)]
def site(A, i, n): d = A.shape[0]; return sp.kron(sp.identity(d ** i), sp.kron(sp.csr_matrix(A), sp.identity(d ** (n - 1 - i))), format='csr')
def ops(S2, n): return [[site(A, i, n) for A in spin(S2)] for i in range(n)]
def dot(X, Y): return sum(a @ b for a, b in zip(X, Y))
def swap(S2, i, j, n):                                    # exchange of two sites as a permutation matrix
    d = S2 + 1; idx = np.arange(d ** n); p, q = d ** (n - 1 - i), d ** (n - 1 - j); a, b = idx // p % d, idx // q % d
    return sp.csr_matrix((np.ones(d ** n), (idx + (b - a) * p + (a - b) * q, idx)), shape=(d ** n,) * 2)
norm = lambda M: abs(M).max() if M.nnz else 0.
# A: system 1 is a ring, system 2 an open chain (S=1/2, 5+5 sites; S=1, 3+4 sites)
for S2, n1, n2 in ((1, 5, 5), (2, 3, 4)):
    n = n1 + n2; O = ops(S2, n); L = min(n1, n2); worst = flip = missing = 0.
    H = sum(dot(O[i], O[(i + 1) % n1]) for i in range(n1)) + sum(dot(O[n1 + i], O[n1 + i + 1]) for i in range(n2 - 1))
    K = lambda x: dot(O[x], O[n1 + x + 1]) + dot(O[n1 + x], O[x + 1]) - dot(O[x], O[x + 1]) - dot(O[n1 + x], O[n1 + x + 1])
    for a in range(L - 2):
        for b in range(a + 1, L - 1):                    # exchange the sites a+1..b
            U = sp.identity((S2 + 1) ** n, format='csr')
            for x in range(a + 1, b + 1): U = U @ swap(S2, x, n1 + x, n)
            worst = max(worst, norm(U @ H @ U - H - K(a) - K(b))); missing = max(missing, norm(U @ H @ U - H - K(a)))
            V = swap(S2, a + 1, n1 + a + 1, n); flip = max(flip, norm(V @ K(a) @ V + K(a)))
    test('A  2S=%d ring %d and open chain %d: exchange identity, K -> -K' % (S2, n1, n2), max(worst, flip) < 1e-12, '%.1e' % max(worst, flip))
    test('A  control: one cut term missing', missing > .5, 'difference %.2f' % missing)
# B: ring of n sites, left half 0..n/2-1, mirror image n-1-j; time reversal Theta(S) = -S
def halves(S2, n):
    h = n // 2; D = (S2 + 1) ** h; o = ops(S2, h); X = sum((dot(o[i], o[i + 1]) for i in range(h - 1)), sp.csr_matrix((D, D))).toarray()
    left, right = [a.toarray() for a in o[0]], [a.toarray() for a in o[h - 1]]
    def energy(C): return (np.vdot(C, X @ C + C @ X) - sum(np.vdot(C, A @ C @ A) for A in left + right)).real / np.vdot(C, C).real
    return D, X, left + right, energy
def abspart(C): U, s, W = np.linalg.svd(C); return (U * s) @ U.conj().T, (W.conj().T * s) @ W
for S2, n in ((1, 4), (1, 6), (1, 8), (2, 4), (3, 4)):
    D, X, cut, energy = halves(S2, n); low = 9.; I = np.eye(D)
    for t in range(200):
        C = rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)); C /= np.linalg.norm(C); P, Q = abspart(C)
        low = min(low, energy(C) - (energy(P) + energy(Q)) / 2)
    M = np.kron(X, I) + np.kron(I, X.T) - sum(np.kron(A, A.T) for A in cut); w, v = np.linalg.eigh(M); C = v[:, 0].reshape(D, D)
    C = C * np.exp(-1j * np.angle(np.trace(C))); P, _ = abspart(C); pos = np.linalg.norm(C - P)
    val = lambda C, F: np.vdot(C, F @ C @ F.conj().T)
    Fs = [rng.normal(size=(D, D)) + 1j * rng.normal(size=(D, D)) for _ in range(200)]; g = [val(C, F) for F in Fs]
    test('B  2S=%d n=%d: E(psi) >= (E(P)+E(Q))/2, 200 random vectors' % (S2, n), low > -1e-10, 'smallest difference %.3f' % low)
    test('B  2S=%d n=%d: ground matrix C >= 0 and <F Theta(F)> >= 0, 200 random F' % (S2, n), pos < 1e-6 and min(x.real for x in g) > 0 and max(abs(x.imag) for x in g) < 1e-9, '|C-P|=%.1e' % pos)
    if (S2, n) == (1, 6): E6 = w[1] - w[0]
    ex = v[:, 1].reshape(D, D); ex = ex * np.exp(-1j * np.angle(np.trace(ex) + 1e-30)); neg = min(min(val(ex, F + F.conj().T).real for F in Fs), min(val(ex, A).real for A in cut))
    test('B  control 2S=%d n=%d: the second level is not reflection positive' % (S2, n), neg < 0, '%.3f' % neg)
print('gap 2S=1 n=6: n*(E1-E0) = %.4f' % (6 * E6))
# C: couplings 1 - s(-1)^x, uniqueness, gap, fields
least = {}; control = 0
for S2, n in ((1, 4), (1, 6), (1, 8), (2, 4), (3, 4)):
    O = ops(S2, n); h = [dot(O[i], O[(i + 1) % n]).toarray().real for i in range(n)]; Sz = [O[i][2].toarray().real for i in range(n)]; I = np.eye(len(h[0]))
    for s in (0., .1, .25, .5):
        J = [1 - s * (-1) ** x for x in range(n)]; w = np.linalg.eigvalsh(sum(j * a for j, a in zip(J, h))); q = n * (w[1] - w[0]) / (2 * (1 - s * s)); least[S2, n, s] = q
        control += n * (w[1] - w[0]) < 4.2; fall = 9.
        if n <= 6:
            for t in range(6):
                b = rng.normal(size=n) * (.2, 1.)[t % 2]
                fall = min(fall, np.linalg.eigvalsh(sum(J[i] * (h[i] - b[i] * (Sz[i] + Sz[(i + 1) % n]) + b[i] ** 2 / 2 * I) for i in range(n)))[0] - w[0])
        test('C  2S=%d n=%d s=%.2f: gap >= 2(1-s^2)/n, E(b) >= E(0)' % (S2, n, s), q >= 1 - 1e-9 and fall > -1e-9, 'gap/bound %.3f' % q)
test('C  control: the bound 4.2/n without (1-s^2) is violated somewhere', control > 0, '%d of %d' % (control, len(least)))
# D: S=1/2 and 1
for S2, N, m in ((1, 4, 4), (1, 6, 4), (2, 4, 2), (2, 3, 4)):
    n = N + m; O = ops(S2, n); ring = sum(dot(O[N + i], O[N + (i + 1) % m]) for i in range(m if m > 2 else 1)); openN = sum(dot(O[i], O[i + 1]) for i in range(N - 1)); c = N // 2 - 1
    close = dot(O[N + m - 1], O[N]); K = dot(O[N + m - 1], O[c + 1]) + dot(O[c], O[N]) - dot(O[c], O[c + 1]) - close
    if m == 2: ring = ring + close                      # a ring of two sites has its bond twice
    A = ring + openN + K; order = list(range(c + 1)) + list(range(N, N + m)) + list(range(c + 1, N)); B = sum(dot(O[order[i]], O[order[i + 1]]) for i in range(n - 1))
    test('D  2S=%d open %d + ring %d + K = open chain of %d sites' % (S2, N, m, n), norm(A - B) < 1e-12, '%.1e' % norm(A - B))
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (1 if sys.platform == 'darwin' else 1024) / 1e6
print('largest memory %.0f MB' % mb); print('RESULT identities:', 'ALL OK' if not bad else 'FAILED'); sys.exit(1 if bad else 0)
