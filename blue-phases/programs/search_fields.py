"""Floating-point search for cubic trial fields.  It produced fields.json and is no part of any proof.
usage: search_fields.py OUT.json GROUP kappa:t kappa:t ...     GROUP = P4_232 or I4_132; the points are visited in this order, each start is the last minimiser
Energy density: mean of (t|Q|^2 + kappa^2(|grad Q|^2 + 2 Q:curl Q))/4 - sqrt6 tr Q^3 + |Q|^4.  Fourier vectors r*n, n integer, |n_i| <= 3."""
import sys, json, itertools, time, os
import numpy as np
from scipy.optimize import minimize
N = 16; AX = (0, 1, 2); S6 = 6 ** .5; T0 = time.time()
B = np.array([np.diag([-1, -1, 2]) / S6, np.diag([1, -1, 0]) / 2 ** .5] + [np.array(m) / 2 ** .5 for m in
     ([[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 1, 0]])])
EPS = np.zeros((3, 3, 3))
for p in itertools.permutations(range(3)): EPS[p] = round(np.linalg.det(np.eye(3)[list(p)]))
C = np.einsum('aij,ikl,blj->kab', B, EPS, B); CUB = np.einsum('aij,bjk,cki->abc', B, B, B)
n1 = np.rint(np.fft.fftfreq(N, 1 / N)).astype(int); K = np.stack(np.meshgrid(n1, n1, n1, indexing='ij'), -1)
MASK = (abs(K).max(-1) <= 3)[..., None]; K2 = (K ** 2).sum(-1)[..., None]; CK = 1j * np.einsum('xyzk,kab->xyzab', K, C)
back = lambda h: np.fft.ifftn(h, axes=AX).real * N ** 3
hat = lambda q: np.fft.fftn(q, axes=AX) / N ** 3 * MASK
def energy(q, t, x, r):
    h = hat(q); q = back(h); c = np.einsum('xyzab,xyzb->xyza', CK, h)
    M2, G, H = (abs(h) ** 2).sum(), (K2 * abs(h) ** 2).sum(), (h.conj() * c).sum().real
    n2 = (q ** 2).sum(-1); g3 = np.einsum('abc,...b,...c->...a', CUB, q, q); M3 = (g3 * q).sum(-1).mean(); M4 = (n2 ** 2).mean()
    g = back(.5 * (t * h + x * (r * r * K2 * h + 2 * r * c))) - 3 * S6 * g3 + 4 * n2[..., None] * q
    return (t * M2 + x * (r * r * G + 2 * r * H)) / 4 - S6 * M3 + M4, back(hat(g)), x * (2 * r * G + 2 * H) / 4, (M2, G, H, M3, M4)
def descend(q, t, x, r, it):
    def f(v):
        E, g, gr, _ = energy(v[:-1].reshape(q.shape), t, x, v[-1]); return E * N ** 3, np.append(g.ravel(), gr * N ** 3)
    R = minimize(f, np.append(q.ravel(), r), jac=True, method='L-BFGS-B', options=dict(maxiter=it, maxcor=15, ftol=1e-15, gtol=1e-8))
    return R.x[:-1].reshape(q.shape), R.x[-1], R.fun / N ** 3
GEN = {'P4_232': [([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], (0, 0, 0)), ([[0, 0, 1], [1, 0, 0], [0, 1, 0]], (0, 0, 0)), ([[0, 1, 0], [1, 0, 0], [0, 0, -1]], (2, 2, 2))],
       'I4_132': [([[-1, 0, 0], [0, -1, 0], [0, 0, 1]], (2, 0, 2)), ([[0, 0, 1], [1, 0, 0], [0, 1, 0]], (0, 0, 0)), ([[0, 1, 0], [1, 0, 0], [0, 0, -1]], (3, 1, 1))]}
def group(gen):   # x -> Rx + t, t in quarters of the cell
    ops = {}; todo = [(np.eye(3, dtype=int), np.zeros(3, int))]
    while todo:
        R, t = todo.pop(); key = (tuple(R.ravel()), tuple(t % 4))
        if key in ops: continue
        ops[key] = (R, t % 4); todo += [(np.array(A) @ R, (np.array(A) @ t + np.array(s)) % 4) for A, s in gen]
    return list(ops.values())
def pol(k):       # unit vector e with i k x e = -|k| e
    k = np.array(k, float); k /= np.linalg.norm(k); a = np.cross(k, [.3, .5, .81]); a /= np.linalg.norm(a); return (a - 1j * np.cross(k, a)) / 2 ** .5 * 1.
def orbit(M, k, G):   # average of M e^{ik.x} + complex conjugate over the group; M complex or a pair of integer matrices
    out = {}
    for R, t in G:
        k2 = R @ np.array(k); f = (1, 1j, -1, -1j)[(-int(k2 @ t)) % 4]; X = f * (R @ M @ R.T)
        for kk, Y in ((tuple(int(v) for v in k2), X), (tuple(int(-v) for v in k2), X.conj())): out[kk] = out.get(kk, 0) + Y
    return out
def field(d):
    h = np.zeros((N, N, N, 5), complex)
    for k, M in d.items(): h[k] += np.einsum('aij,ij->a', B, M)
    return back(h)
def helix(t, x):  # min of f(a,b) over all one-dimensional states, floating point
    a = np.linspace(-1.6, 1.6, 64001); d = (t - x) / 4; b = np.maximum(0, (3 * a - 2 * a * a - d) / 2); return (t * a * a / 4 + d * b - 3 * a * b + a ** 3 + (a * a + b) ** 2).min()
def window(m, r, x):  # t-interval on which the fixed field beats all one-dimensional states (concave difference)
    M2, G, H, M3, M4 = m; E = lambda t: (t * M2 + x * (r * r * G + 2 * r * H)) / 4 - S6 * M3 + M4; g = lambda t: helix(t, x) - E(t)
    ts = np.linspace(x - .6, x + 1.2, 181); v = [g(t) for t in ts]; i = int(np.argmax(v))
    if v[i] <= 0: return None
    out = []
    for s in (-1, 1):
        a, b = ts[i], ts[i] + s * 2.
        for _ in range(40): c = (a + b) / 2; a, b = (c, b) if g(c) > 0 else (a, c)
        out.append(round(float(a), 4))
    return out
def main():
    out, name, pts = sys.argv[1], sys.argv[2], [tuple(float(v) for v in a.split(':')) for a in sys.argv[3:]]
    G = group(GEN[name]); rng = np.random.default_rng(0); stars = [(1, 0, 0), (1, 1, 0)] if name == 'P4_232' else [(1, 1, 0), (2, 1, 1), (2, 0, 0)]; best = None
    for _ in range(8):
        q = 0
        for k in stars:
            e = pol(k); f = field(orbit(np.outer(e, e) * np.exp(1j * rng.uniform(0, 2 * np.pi)), k, G)); nn = np.sqrt((f ** 2).sum(-1).mean())
            if nn > 1e-8: q = q + f / nn * (.4 if k == stars[0] else .25)
        R = descend(q, 1.4883, .64, .86 if name == 'P4_232' else .53, 60)
        if best is None or R[2] < best[2] - 1e-7: best = R
    q, r, E = best; rec = json.load(open(out)) if os.path.exists(out) else []
    for kap, t in pts:
        x = kap * kap; q, r, E = descend(q, t, x, r, 160); h = hat(q); d = {}; seen = set(); den = 10 ** 6
        for k in sorted(map(tuple, K[MASK[..., 0]].tolist()), key=lambda k: (sum(v * v for v in k), k)):
            if k in seen: continue
            orb = orbit(np.zeros((3, 3)), k, G); seen |= set(orb); M = np.einsum('a,aij->ij', h[k], B)
            if np.linalg.norm(M) < 1.2e-3: continue
            mult = 2 * len(G) / len(orb); re, im = (np.rint(Z * den / mult).astype(int) for Z in (M.real, M.imag))   # exact group average of integers
            for Z in (re, im): Z[1, 0], Z[2, 0], Z[2, 1] = Z[0, 1], Z[0, 2], Z[1, 2]; Z[2, 2] = -Z[0, 0] - Z[1, 1]
            for kk, Y in orbit(re + 1j * im, k, G).items():
                if abs(Y).max() > 0: d[kk] = Y
        r = round(r, 3); E2, _, _, m = energy(field({k: v / den for k, v in d.items()}), t, x, r)
        print('%s kappa %.3f t %.4f  minimum %.6f  rounded field %.6f  1D %.6f  r %.3f vectors %d' % (name, kap, t, E, E2, helix(t, x), r, len(d)),
              ' windows', {kk: window(m, r, kk * kk) for kk in (.3, .4, .5, .6, .8, 1., 1.2, 1.5, 2., 2.5, 3.)}, round(time.time() - T0), flush=True)
        rec.append(dict(group=name, design=[kap, t], r=[int(round(r * 1000)), 1000], den=den, modes=[[list(k), np.rint(v.real).astype(int).tolist(), np.rint(v.imag).astype(int).tolist()] for k, v in sorted(d.items())]))
        json.dump(rec, open(out, 'w'))
    print('RESULT search done', len(rec), 'fields')
if __name__ == '__main__': main()
