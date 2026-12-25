# Gluing of two copies on small clusters: the two-copy form of the Hamiltonians, the inequality Z(p,q)^2 <= Z(p,p) Z(q,q) of
# Lemma 2.1, a control where the interaction matrix is not positive, and the bound for antihermitian insertions (Section 3.5).
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); bad = 0
def modes(n):
    Z = np.diag([1., -1.]); a = np.array([[0, 1.], [0, 0]]); out = []
    for k in range(n):
        m = np.eye(1)
        for j in range(n): m = np.kron(m, Z if j < k else (a if j == k else np.eye(2)))
        out.append(m)
    return out
dg = lambda x: x.conj().T
def logZ(H, b): e = np.linalg.eigvalsh(H); return -b * e[0] + np.log(np.exp(-b * (e - e[0])).sum())
def check(ok, text):
    global bad; bad += not ok; print(('ok   ' if ok else 'FAIL ') + text)
# 1. two-copy forms -------------------------------------------------------------------------------------------------------------
ring = [(0, 1), (1, 2), (2, 3), (0, 3)]; f = modes(8); I = np.eye(256); up, dn = f[:4], f[4:]
W = rng.normal(size=(4, 4)); W = W + W.T; t = {b: rng.normal() for b in ring}
n = lambda c, x: dg(c[x]) @ c[x]; s = [1, -1, 1, -1]
H = sum(t[b] * (dg(c[b[0]]) @ c[b[1]] + dg(c[b[1]]) @ c[b[0]]) for b in ring for c in (up, dn)) + .5 * sum(W[x, y] * (n(up, x) + n(dn, x) - I) @ (n(up, y) + n(dn, y) - I) for x in range(4) for y in range(4))
d = [s[x] * dg(dn[x]) for x in range(4)]; m = lambda c, x: n(c, x) - .5 * I
h = lambda c: sum(t[b] * (dg(c[b[0]]) @ c[b[1]] + dg(c[b[1]]) @ c[b[0]]) for b in ring) + .5 * sum(W[x, y] * m(c, x) @ m(c, y) for x in range(4) for y in range(4))
check(np.linalg.norm(H - h(up) - h(d) + sum(W[x, y] * m(up, x) @ m(d, y) for x in range(4) for y in range(4))) < 1e-10, 'repulsion, ring: H = h + Theta(h) - sum W_xy B_x Theta(B_y)')
g = modes(6); J = np.eye(64); hexa = [(i, (i + 1) % 6) for i in range(6)]; V = 1.7
g1 = [(q + dg(q)) if x % 2 == 0 else (-1j * q + 1j * dg(q)) for x, q in enumerate(g)]; g2 = [(q - dg(q)) / 1j if x % 2 == 0 else (-1j * q - 1j * dg(q)) / 1j for x, q in enumerate(g)]
H6 = sum(-(dg(g[x]) @ g[y] + dg(g[y]) @ g[x]) + V * (dg(g[x]) @ g[x] - .5 * J) @ (dg(g[y]) @ g[y] - .5 * J) for x, y in hexa); M6 = 0
for b in hexa:
    x, y = b if b[0] % 2 == 0 else b[::-1]; B1, B2 = 1j * g1[x] @ g1[y], 1j * g2[x] @ g2[y]; M6 = M6 - .5 * (B1 + B2) - V / 4 * B1 @ B2
check(np.linalg.norm(H6 - M6) < 1e-10, 'spinless, hexagon: hopping and repulsion in Majorana form')
# 2. gluing inequality ----------------------------------------------------------------------------------------------------------
c = modes(4); E = np.eye(16); b4 = [dg(q) @ q - .5 * E for q in c]
def two(p, q, G): return np.kron(p, E) + np.kron(E, q.conj()) - sum(G[x, y] * np.kron(b4[x], b4[y]) for x in range(4) for y in range(4))
def element():
    A = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4)); X = sum(A[x, y] * dg(c[x]) @ c[y] for x in range(4) for y in range(4)); return X + dg(X) + sum(rng.normal() * b4[x] @ b4[x - 1] for x in range(4))
for name, G in (('random G >= 0', None), ('G = U + V adjacency, ring, U = 4, V = 1.6', 4 * np.eye(4) + 1.6 * np.roll(np.eye(4), 1, 0) + 1.6 * np.roll(np.eye(4), -1, 0))):
    worst = 9.
    for b in (.7, 4.):
        for _ in range(4):
            X = rng.normal(size=(4, 4)); K = X @ X.T / 4 if G is None else G; p, q = element(), element()
            worst = min(worst, .5 * (logZ(two(p, p, K), b) + logZ(two(q, q, K), b)) - logZ(two(p, q, K), b))
    check(worst > -1e-9, 'Lemma 2.1, %s: smallest margin of the logarithms %.4f' % (name, worst))
G = np.eye(4) + 2 * np.roll(np.eye(4), 1, 0) + 2 * np.roll(np.eye(4), -1, 0); worst = 9.
h4 = -sum(dg(c[x]) @ c[y] + dg(c[y]) @ c[x] for x, y in ring); a = sum(s[x] * b4[x] for x in range(4))
worst = min(.5 * (logZ(two(h4 + l * a, h4 + l * a, G), 5.) + logZ(two(h4 - l * a, h4 - l * a, G), 5.)) - logZ(two(h4 + l * a, h4 - l * a, G), 5.) for l in (.1, .5))
check(worst < 0, 'control, G not positive (U = 1, V = 2): the inequality fails, margin %.4f' % worst)
# 3. antihermitian insertions: triangle with attraction, two boxes, each with two time slices and at most one event per slice --------
c = modes(3); D = 8; E = np.eye(D); m3 = [dg(q) @ q - .5 * E for q in c]; gg, beta, dt = 1.1, 3., .3
h = sum(rng.normal() * (dg(c[x]) @ c[y] + dg(c[y]) @ c[x]) for x, y in ((0, 1), (1, 2), (0, 2))) + .4 * m3[0]
H = np.kron(h, E) + np.kron(E, h) - gg * sum(np.kron(q, q) for q in m3)
def expm(X, b): e, v = np.linalg.eigh(X); return (v * np.exp(-b * e)) @ dg(v)
E1, rest = expm(h, dt), expm(H, beta - 4 * dt); ops = [(1., E)] + [(gg * dt, q) for q in m3]
sl = [(np.sqrt(u * v), E1 @ x @ E1 @ y) for u, x in ops for v, y in ops]; K = len(sl)
box = lambda C: sum(C[i, j] * sl[i][0] * sl[j][0] * np.kron(sl[i][1], sl[j][1].conj()) for i in range(K) for j in range(K) if abs(C[i, j]) > 1e-14)
B0 = box(np.eye(K)); Z = np.trace(rest @ B0 @ B0).real; top = 0
for lam in (.2, 1., 4.):
    for _ in range(3):
        C = []
        for q in range(2):
            Y = rng.normal(size=(K, K)) + 1j * rng.normal(size=(K, K)); Y = Y - dg(Y); C.append(np.eye(K) + lam * Y / np.linalg.norm(Y, 2))
        top = max(top, abs(np.trace(rest @ box(C[0]) @ box(C[1]))) / Z / (1 + lam ** 2))
check(top <= 1 + 1e-9, 'Lemma 3.5: largest |Z_lambda| / (Z (1 + lambda^2)) = %.4f' % top)
print('RESULT ok' if not bad else 'RESULT FAIL')
