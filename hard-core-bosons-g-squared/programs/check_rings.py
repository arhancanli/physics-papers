"""Checks for rings with attraction -2t <= V <= 0 (floating point), t = 1, c^2 = 2 + V.
A  local identity [h_12, L_1 L_2] = m (M_1 L_2 - L_1 M_2), and Q H = H Q, Q f = lambda f
B  exact count: sums over all pairs of histories of the row matrix, with the pairing weights
   p_v = D, p_c = p_h = 1 - D (D = -V/2), against products of matrices
C  g <= g^2 on rings of 3 to 9 sites; control: the count with V > 0 has negative weights"""
import sys, itertools, math
import numpy as np
bad = []
def xx(a, b, n=3):
    M = np.zeros((1 << n, 1 << n))
    for s in range(1 << n):
        if (s >> a & 1) != (s >> b & 1): M[s ^ (1 << a) ^ (1 << b), s] = 1
    return M
def zz(a, b, n=3): return np.diag([1. if (s >> a & 1) == (s >> b & 1) else -1. for s in range(1 << n)])
def rows(L, c):
    """row matrix as a list: in-state -> [(out-state, occupation of the L links, weight)]"""
    R = []
    for s in range(1 << L):
        out = []
        for h in (0, 1):
            st = [(h, 0, (), 1.)]
            for j in range(L):
                nw = []
                for a, o, lk, w in st:
                    b = s >> j & 1; nw.append((a, o | b << j, lk + (a,), w))
                    if a != b: nw.append((b, o | a << j, lk + (a,), w * c))
                st = nw
            out += [(o, lk, w) for a, o, lk, w in st if a == h]
        R.append(out)
    return R
def ham(L, V):
    H = np.zeros((1 << L, 1 << L))
    for s in range(1 << L):
        for j in range(L):
            k = (j + 1) % L
            if (s >> j & 1) and (s >> k & 1): H[s, s] += V
            if (s >> j & 1) != (s >> k & 1): H[s ^ (1 << j) ^ (1 << k), s] -= 1
    return H
def qmat(R):
    Q = np.zeros((len(R), len(R)))
    for s, l in enumerate(R):
        for o, _, w in l: Q[o, s] += w
    return Q
def lower(L, x):
    B = np.zeros((1 << L, 1 << L))
    for s in range(1 << L):
        if s >> x & 1: B[s ^ (1 << x), s] = 1
    return B
e1 = e2 = e3 = 0.
for V in (-2., -1.3, -.4, 0., .9, 2.):
    c = math.sqrt(2 + V); I = np.eye(8); h = -xx(1, 2) + V / 4 * zz(1, 2); L1, L2 = I + c * xx(0, 1), I + c * xx(0, 2); m = -(1 + V / 2)
    e1 = max(e1, abs(h @ L1 @ L2 - L1 @ L2 @ h - m * (zz(0, 1) @ L2 - L1 @ zz(0, 2))).max())
    for L in (3, 5, 6):
        H = ham(L, V); Q = qmat(rows(L, c)); e2 = max(e2, abs(H @ Q - Q @ H).max() / abs(Q).max())
        for n in range(1, L):
            I_ = [s for s in range(1 << L) if bin(s).count('1') == n]; w, U = np.linalg.eigh(H[np.ix_(I_, I_)]); f = U[:, 0]; q = Q[np.ix_(I_, I_)] @ f
            e3 = max(e3, abs(q - (f @ q) * f).max() / abs(q).max())
print('A  local identity %.1e, commutator %.1e, eigenvector %.1e' % (e1, e2, e3))
if max(e1, e2, e3) > 1e-10: bad.append('A')

def histories(L, R, ops, T0):
    st = [((T0,), (), 1.)]
    for op in ops:
        nw = []
        for v, lk, w in st:
            s = v[-1]
            if op == 'Q': nw += [(v + (o,), lk + (l,), w * u) for o, l, u in R[s]]
            elif op == 'S': nw.append((v + (s,), lk, w))
            elif op[0] == 'b' and s >> op[1] & 1: nw.append((v + (s ^ (1 << op[1]),), lk, w))
            elif op[0] == 'a' and not s >> op[1] & 1: nw.append((v + (s ^ (1 << op[1]),), lk, w))
        st = nw
    return [h for h in st if h[0][-1] == T0]
def count(L, V, ops, T0, x):
    c = math.sqrt(2 + V); D = -V / 2; R = rows(L, c); plain = ['Q' if o == 'Q' else 'S' for o in ops]
    H1, H2 = histories(L, R, ops, T0), histories(L, R, plain, T0); tot = mean = 0.; neg = 0; lx = [i for i, o in enumerate(ops) if o[0] == 'a'][0]
    for v1, k1, w1 in H1:
        for v2, k2, w2 in H2:
            J = {}; four = []; r = 0
            def join(a, b): J.setdefault(a, []).append(b); J.setdefault(b, []).append(a)
            for l, o in enumerate(ops):
                dn, up = v1[l] ^ v2[l], v1[l + 1] ^ v2[l + 1]
                for z in range(L):
                    a, b = ('v', z, l), ('v', z, l + 1)
                    if o != 'Q':
                        if dn >> z & 1 and up >> z & 1: join(a, b)
                        continue
                    hi, ho = ('h', z, l), ('h', (z + 1) % L, l); legs = []
                    if k1[r][z] != k2[r][z]: legs.append(hi)
                    if dn >> z & 1: legs.append(a)
                    if k1[r][(z + 1) % L] != k2[r][(z + 1) % L]: legs.append(ho)
                    if up >> z & 1: legs.append(b)
                    assert len(legs) in (0, 2, 4)
                    if len(legs) == 2: join(*legs)
                    if len(legs) == 4:
                        ver, cro, hor = ((hi, ho), (a, b)), ((hi, b), (a, ho)), ((hi, a), (ho, b)); li, si, lo = k1[r][z], v1[l] >> z & 1, k1[r][(z + 1) % L]
                        if li == si: four.append(((ver, D), (cro, 1 - D)))
                        elif li == lo: four.append(((ver, D), (hor, 1 - D)))
                        else: four.append(((cro, .5), (hor, .5)))
                r += o == 'Q'
            start = [p for p in (('v', x, lx), ('v', x, lx + 1)) if (v1[p[2]] ^ v2[p[2]]) >> x & 1]; assert len(start) == 1
            for ch in itertools.product(*four):
                w = w1 * w2; N = {k: list(q) for k, q in J.items()}
                for prs, p in ch:
                    w *= p
                    for a, b in prs: N.setdefault(a, []).append(b); N.setdefault(b, []).append(a)
                neg += w < 0; cur, prev, k = start[0], None, 0
                while True:
                    nx = [q for q in N.get(cur, []) if q != prev] if prev is not None else N.get(cur, [])
                    if not nx: break
                    n_ = nx[0]; k += cur[0] == 'v' and n_[0] == 'v' and ops[min(cur[2], n_[2])] == 'S' and cur[1] == n_[1]; prev, cur = cur, n_
                assert k % 2 == 1
                tot += w; mean += w * k
    return tot, mean, neg
worst = 0.; np_ = 0
for L, V, mid, n, x, y in [(3, -1.2, 0, 1, 0, 1), (3, -.5, 1, 2, 2, 0), (4, -1.2, 0, 2, 0, 2), (4, 0., 0, 2, 1, 1), (4, -1.7, 0, 3, 0, 1), (4, -.8, 1, 2, 0, 2), (3, -1., 2, 2, 1, 1), (3, .9, 1, 2, 2, 0)]:
    ops = ['Q', ('b', y)] + ['Q'] * mid + ['S', ('a', x), 'Q']; T0 = (1 << n) - 1; Q = qmat(rows(L, math.sqrt(2 + V))); P = np.linalg.matrix_power(Q, mid); B = [lower(L, z) for z in range(L)]
    tot, mean, neg = count(L, V, ops, T0, x); al = lambda A: A[T0, T0]; Qm = np.linalg.matrix_power(Q, mid + 2)
    zxy = al(Q @ B[x].T @ P @ B[y] @ Q) * al(Qm); rhs = sum(al(Q @ B[x].T @ B[z] @ P @ Q) * al(Q @ B[z].T @ P @ B[y] @ Q) for z in range(L))
    er = max(abs(tot - zxy), abs(mean - rhs)) / rhs; worst = max(worst, er)
    print('B  L=%d N=%d V=%+.1f rows between %d: ratio %.6f, mean crossings %.6f, negative weights %d' % (L, n, V, mid, rhs / zxy, mean / tot, neg))
    if (neg > 0) != (V > 0): bad.append('B-sign')
if worst > 1e-10: bad.append('B')
lo = 9.; sr = 9.
for L in range(3, 10):
    for V in (-2., -1.5, -.7, 0.):
        H = ham(L, V); B = [lower(L, z) for z in range(L)]; F = []
        for n in range(L + 1):
            I_ = [s for s in range(1 << L) if bin(s).count('1') == n]; w, U = np.linalg.eigh(H[np.ix_(I_, I_)]); f = np.zeros(1 << L); f[I_] = abs(U[:, 0]); F.append(f)
        for n in range(1, L + 1):
            R = np.array([b @ F[n] for b in B]); g = R @ R.T; lo = min(lo, (g @ g - g).min()); sr = min(sr, ((R @ F[n - 1]) ** 2).sum())
print('C  rings 3 to 9: min of g^2-g %.1e, min sum rule %.12f' % (lo, sr))
if lo < -1e-10 or sr < 1 - 1e-10: bad.append('C')
print('ALL CHECKS PASSED' if not bad else 'FAILED: ' + ' '.join(bad)); sys.exit(bool(bad))
