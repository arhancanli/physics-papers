"""Floating-point test (not part of the proof): two blocks joined by one bond, the Hamiltonian (2.2) with all electrons on their twelve sites.

It uses nothing of the mirror form, of the letters or of (H2); it is written from the table of the model.  Compared with Lemma 6.2:
second-order energies, J0, Delta, F, the sign of F, the sign of the pair hopping and the size of the s-wave correlation.
Sites: block 0 = 0..3, p=4, p'=5; block 1 = 6..9, p=10, p'=11.  Fermion order: all up sites, then all down sites.
"""
import sys, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
U, V, tp, G = 2., 2., .75, 6.
mu = -0.60060705972476423336
J0, De, F, C0, cD = 1.86890511277862, .592253152017150, -.185435786102774, 2.18156728382, 3.27098516542564
bits = np.array([bin(i).count('1') for i in range(1 << 12)])


def strings(n, g0, g1):
    return [s for s in range(1 << 12) if bits[s & 0b001111001111] == n and bits[s & (3 << 4)] == g0 and bits[s & (3 << 10)] == g1]


def hop(S, x, y):                                       # c*_x c_y for one spin
    ix = {s: i for i, s in enumerate(S)}
    r, c, v = [], [], []
    for j, s in enumerate(S):
        if s >> y & 1:
            t = s ^ (1 << y)
            g = bits[t & ((1 << y) - 1)]
            if t >> x & 1:
                continue
            g += bits[t & ((1 << x) - 1)]
            t |= 1 << x
            if t in ix:
                r.append(ix[t]); c.append(j); v.append((-1.) ** g)
    return sp.csr_matrix((v, (r, c)), shape=(len(S),) * 2)


class Two:
    def __init__(s, nu, nd, glue=((1, 1), (0, 0)), signE=1):       # glue: (up in block 0, block 1), (down in block 0, block 1)
        s.Su, s.Sd = strings(nu, *glue[0]), strings(nd, *glue[1])
        a, b = len(s.Su), len(s.Sd)
        s.dim = a * b
        occ = lambda S: np.array([[x >> i & 1 for i in range(12)] for x in S], float)
        ou, od = occ(s.Su), occ(s.Sd)
        n = (ou[:, None, :] + od[None, :, :]).reshape(-1, 12)
        dd = (ou[:, None, :] * od[None, :, :]).reshape(-1, 12)

        def one(t):
            Ku = sum(t[k] * hop(s.Su, *k) for k in t)
            Kd = sum(t[k] * hop(s.Sd, *k) for k in t)
            return (sp.kron(Ku, sp.identity(b)) + sp.kron(sp.identity(a), Kd)).tocsr()
        t = {}
        diag = np.zeros(s.dim)
        for B, (pot, xp) in enumerate(((-2 - mu, -6.), (-2 + mu, -10.))):
            o = 6 * B
            for i in range(4):
                j = (i + 1) % 4
                t[o + i, o + j] = t[o + j, o + i] = -1.
            t[o + 4, o + 5] = t[o + 5, o + 4] = -tp
            N = n[:, o:o + 4].sum(1)
            diag += U * dd[:, o:o + 4].sum(1) + V * n[:, o + 4] * N + pot * N + xp * n[:, o + 4]
            diag += G * (dd[:, o + 4] + dd[:, o + 5] + n[:, o + 4] * n[:, o + 5])
        s.H0 = one(t) + sp.diags(diag)
        s.field = sp.diags(n[:, :4].sum(1) - n[:, 6:10].sum(1))    # the term nu (N_even - N_odd)
        w = {}
        for (a_, b_), z in (((0, 2), 1), ((1, 3), signE)):
            for x, wx in ((a_, 1), (b_, -1)):
                for y, wy in ((a_, 1), (b_, -1)):
                    w[x, 6 + y] = w[6 + y, x] = -z * wx * wy / 2
        s.W, s.n = one(w), n


def pairmat(src, dst, B, sign):                         # sum_i sign^i (c_{i+1,dn}c_{i,up}+c_{i,dn}c_{i+1,up}) on block B
    def an(S, T, y):
        ix = {s: i for i, s in enumerate(T)}
        r, c, v = [], [], []
        for j, s in enumerate(S):
            if s >> y & 1:
                r.append(ix[s ^ (1 << y)]); c.append(j); v.append((-1.) ** bits[s & ((1 << y) - 1)])
        return sp.csr_matrix((v, (r, c)), shape=(len(T), len(S)))
    q = (-1.) ** (bits[src.Su[0]] - 1)
    M = 0
    for i in range(4):
        j = (i + 1) % 4
        for d, u in ((j, i), (i, j)):
            M = M + sign ** i * q * sp.kron(an(src.Su, dst.Su, 6 * B + u), an(src.Sd, dst.Sd, 6 * B + d))
    return M.tocsr()


def low(H, k):
    w, v = sl.eigsh(H, k=k, which='SA', ncv=40, tol=1e-12, v0=np.ones(H.shape[0]))
    i = np.argsort(w)
    return w[i], v[:, i]


S = {N: Two(N // 2, N // 2) for N in (6, 8, 10)}
# N_0 - N_1 commutes with H0; a small multiple of it separates the two degenerate vectors with N=8
K = {N: low(S[N].H0 + .001 * S[N].field, k) for N, k in ((6, 1), (8, 2), (10, 1))}
e0 = K[6][1][:, 0] @ (S[6].H0 @ K[6][1][:, 0])
print('dimensions', {N: S[N].dim for N in S}, ' lowest levels of the uncoupled blocks', {N: [float(round(v @ (S[N].H0 @ v) - e0, 9)) + 0. for v in K[N][1].T] for N in K})
nb = S[8].n[:, :4].sum(1)
v44, v26 = [max((K[8][1][:, i] * (nb == m) for i in (0, 1)), key=np.linalg.norm) for m in (4, 2)]
v44, v26 = v44 / np.linalg.norm(v44), v26 / np.linalg.norm(v26)
vec = {6: [K[6][1][:, 0]], 8: [v44, v26], 10: [K[10][1][:, 0]]}
H2 = {}
for N in vec:
    A = S[N].H0 - e0 * sp.identity(S[N].dim)
    X = []
    for v in vec[N]:
        r = S[N].W @ v
        x, _ = sl.cg(A, r, rtol=1e-12, maxiter=5000)
        assert np.linalg.norm(A @ x - r) < 1e-8
        X.append(x)
    H2[N] = -np.array([[(S[N].W @ u) @ x for x in X] for u in vec[N]])
P0, P1 = pairmat(S[8], S[6], 0, -1), pairmat(S[8], S[6], 1, -1)
T0, T1 = pairmat(S[8], S[6], 0, 1), pairmat(S[8], S[6], 1, 1)
sg = np.sign((vec[6][0] @ (P0 @ v44)) * (vec[6][0] @ (P1 @ v26)))
own = [H2[6][0, 0], H2[10][0, 0], H2[8][0, 0], H2[8][1, 1], sg * H2[8][0, 1]]
pre = [-C0 + J0 * De / 4] * 2 + [-C0 - J0 * De / 4 - 2 * F, -C0 - J0 * De / 4 + 2 * F, -J0 / 2]
print('second order in units of lambda^2, states (2,4) (4,6) (4,4) (2,6), pair hopping')
print('   electrons on sites     ', np.round(own, 6))
print('   from J0, Delta, F, C0  ', np.round(pre, 6), ' C0 = %.6f' % C0)
bad = np.abs(np.array(own) - pre).max() > 2e-6
rows = []
for lam in (.04, .02, .01):
    w = {N: low(S[N].H0 + lam * S[N].W, 2 if N == 8 else 1) for N in S}
    psi, z = w[8][1][:, 0], w[8][0]
    q = ((z[1] - z[0]) / lam ** 2, (w[6][0][0] + w[10][0][0] - z.sum()) / lam ** 2)
    rows.append(q)
    print('lambda %.2f: splitting/lambda^2 %.6f, second combination %.6f, <D0* D1> = %+.5f, s-wave <S0* S1> = %+.1e' % (lam, *q, (P0 @ psi) @ (P1 @ psi), (T0 @ psi) @ (T1 @ psi)))
    bad |= (P0 @ psi) @ (P1 @ psi) < 1
r = np.array(rows)
r1 = (4 * r[1:] - r[:-1]) / 3
r2 = (16 * r1[1] - r1[0]) / 15
print('extrapolated %.6f %.6f ; predicted (J0^2+16F^2)^(1/2) = %.6f, J0 Delta = %.6f' % (*r2, np.hypot(J0, 4 * F), J0 * De))
bad |= abs(r2[0] - np.hypot(J0, 4 * F)) > 1e-4 or abs(r2[1] - J0 * De) > 1e-4
print('sign of F: one bond with nu = f lambda^2 F, predicted splitting/lambda^2 = (J0^2+16(1-f)^2F^2)^(1/2)')
for f in (1, -1):
    p, s = np.hypot(J0, 4 * (1 - f) * F), []
    for lam in (.04, .02, .01):
        w = low(S[8].H0 + lam * S[8].W + f * lam ** 2 * F * S[8].field, 2)[0]
        s.append((w[1] - w[0]) / lam ** 2)
    e = ((16 * (4 * s[2] - s[1]) - (4 * s[1] - s[0])) / 45)
    print('   f = %+d: %.5f %.5f %.5f, extrapolated %.5f, predicted %.5f' % (f, *s, e, p))
    bad |= abs(e - p) > 1e-3
C = Two(4, 4, signE=-1)
psi = low(C.H0 + .02 * C.W, 1)[1][:, 0]
x = (P0 @ psi) @ (P1 @ psi)
print('control, contact A*A\'-E*E\' (other names of the sites 1 and 3 in block 1): <D0* D1> = %+.5f, negative as expected' % x)
bad |= x > -1
C = Two(4, 4, glue=((1, 0), (0, 1)))
print('spins of the localised electrons up/down instead of up/up: levels change by %.1e' % np.abs(low(C.H0 + .04 * C.W, 2)[0] - low(S[8].H0 + .04 * S[8].W, 2)[0]).max())
print('memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
print('FAILED' if bad else 'RESULT two blocks: agreement with J0, Delta, F, the sign of F and the sign of the pair hopping')
sys.exit(1 if bad else 0)
