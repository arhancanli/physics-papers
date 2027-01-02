# Floating-point reading of the formal definitions (lean/Chain/Model.lean, MainStatement.lean; lean/TwoLevel/Statement.lean).
# Left side: word for word as in the Lean files. Right side: the Hamiltonian (1) of the paper from Kronecker products. No proof, a test of meaning.
import itertools, math, sys
import numpy as np
bad = 0
def say(ok, text):
    global bad
    bad += not ok
    print(("ok    " if ok else "WRONG ") + text)
# ---- the Lean definitions
def allowed(s, ring=True):                      # Allowed: for all x in Fin (n+1), not (s x and s (x+1)); x+1 is taken modulo n+1
    n1 = len(s)
    return all(not (s[x] and s[(x + 1) % n1]) for x in range(n1 if ring else n1 - 1))
def words(n, ring=True): return [s for s in itertools.product((False, True), repeat=n + 1) if allowed(s, ring)]
def ham(n, D, sg=1.0, ring=True, flip=0.5, W=None):
    W = W or words(n, ring)
    A = np.array(W, dtype=np.int8)
    dist = (A[:, None, :] != A[None, :, :]).sum(2) if len(W) < 400 else None
    if dist is None:
        ix = {w: i for i, w in enumerate(W)}; H = np.zeros((len(W),) * 2)
        for w, i in ix.items():
            for x in range(n + 1):
                v = w[:x] + (not w[x],) + w[x + 1:]
                if v in ix: H[i, ix[v]] = sg * flip
    else: H = np.where(dist == 1, sg * flip, 0.0)
    H[np.diag_indices(len(W))] = -D * A.sum(1)
    return H
def energy(n, D, **k): return np.linalg.eigvalsh(ham(n, D, **k))
def one_vacuum(e, D, c=0.1): return bool(np.all(e[1:] >= e[0] + c * abs(D)))                         # best choice of i0: the lowest state
def two_vacua(e, D, n, c=3 / 160, tol=1e-9): return bool(e[1] <= e[0] + 3 * D / 512 * math.exp(-(n + 1) / 20) + tol and np.all(e[2:] >= e[1] + c * D))
# ---- the Hamiltonian (1) of the paper, from products of 2x2 matrices, P as a product of (1 - n_x n_{x+1})
def paper(N, D):
    sx = np.array([[0., 1], [1, 0]]); nn = np.diag([0., 1]); I = np.eye(2)
    def at(x, a):
        M = np.eye(1)
        for y in range(N): M = np.kron(M, a if y == x else I)
        return M
    n = [at(x, nn) for x in range(N)]; P = np.eye(2 ** N)
    for x in range(N): P = P @ (np.eye(2 ** N) - n[x] @ n[(x + 1) % N])
    H = sum(0.5 * P @ at(x, sx) @ P for x in range(N)) - D * sum(P @ n[x] @ P for x in range(N))
    keep = np.flatnonzero(np.diag(P) > .5)
    return H[np.ix_(keep, keep)]
print("A. the matrix `ham n D 1` against equation (1) of the paper, entry by entry")
for N in (2, 3, 4, 5, 6, 8):
    d = max(abs(ham(N - 1, D) - paper(N, D)).max() for D in (-12., -.3, .7, 400.))
    say(d == 0, f"N = {N}: {len(words(N-1))} allowed words, largest difference of an entry {d:g}")
say(all(abs(energy(N - 1, D) - energy(N - 1, D, sg=-1.)).max() < 1e-9 for N in (4, 6, 8) for D in (-12., .7, 30.)), "sign of the flip term does not change the energies (N = 4, 6, 8)")
W0 = lambda n: words(n)
say(abs(ham(5, .7, ring=False).shape[0] - paper(6, .7).shape[0]) > 0, "changed version noticed: open line in place of the ring (N = 6) has another number of words")
say(abs(ham(5, .7, flip=1.) - paper(6, .7)).max() > .4, "changed version noticed: flip entry 1 in place of 1/2")
say(abs(ham(5, -.7) - paper(6, .7)).max() > .4, "changed version noticed: detuning with the other sign")
print("B. OneVacuum: gap >= |D|/10 for D <= -12, N >= 4, even or odd")
r = [(N, D, (lambda e: (e[1] - e[0]) / abs(D))(energy(N - 1, D))) for N in (4, 5, 6, 7, 8, 9) for D in (-12., -13.7, -50., -1000.)]
say(all(one_vacuum(energy(N - 1, D), D) for N, D, _ in r), f"holds in {len(r)} cases; (E_1 - E_0)/|D| between {min(x[2] for x in r):.4f} and {max(x[2] for x in r):.4f}")
say(not one_vacuum(energy(5, -12.), -12., c=1.02), "changed version noticed: 1.02 |D| in place of |D|/10 fails")
say(not one_vacuum(energy(5, 12.), -12.), "changed version noticed: D = +12 fails")
print("C. TwoVacua: splitting <= (3D/512) exp(-N/20), others >= 3D/160 above both, D >= 400, N >= 4 even")
for N in (4, 6, 8):
    for D in (400., 1000.):
        e = energy(N - 1, D)
        say(two_vacua(e, D, N - 1, tol=0), f"N = {N}, D = {D:g}: E_1 - E_0 = {e[1]-e[0]:.1e} (allowed {3*D/512*math.exp(-N/20):.2f}), (E_2 - E_1)/D = {(e[2]-e[1])/D:.4f} (needed {3/160:.4f})")
say(not any(two_vacua(energy(N - 1, 400.), 400., N - 1) for N in (5, 7, 9)), "changed version noticed: fails for odd N = 5, 7, 9")
say(not two_vacua(energy(5, -400.), 400., 5), "changed version noticed: fails at D = -400")
free = list(itertools.product((False, True), repeat=6))
say(not two_vacua(energy(5, 400., W=free), 400., 5), "changed version noticed: fails without blockade")
say(not two_vacua(energy(5, 400.), 400., 5, c=1.02), "changed version noticed: 1.02 D in place of 3D/160 fails")
def trot(n, D, b, m):                            # trot n (b D) (b/2) (1/m): one time step
    W = words(n); A = np.array(W, dtype=float); dist = (A[:, None, :] != A[None, :, :]).sum(2); t = 1.0 / m
    return np.exp(t * b * D * A.sum(1))[:, None] * (t * b / 2) ** dist
print("D. exists_kappa: one family of numbers for all N >= 2 (operator along the ring with m time steps; limit from m = 4, 6, 8, 10)")
def kap(m, D, b, block=True):
    P = np.array(list(itertools.product((0, 1), repeat=m)), dtype=np.int8); t = 1.0 / m; c, h = b * D, b / 2
    w = np.prod(np.where(P == 1, math.exp(t * c), 1.) * np.where(P == np.roll(P, -1, 1), 1., t * h), axis=1)
    K = (P.astype(float) @ P.T.astype(float) == 0) if block else np.ones((len(P),) * 2)
    return np.linalg.eigvalsh(np.sqrt(w)[:, None] * K * np.sqrt(w)[None, :])
for D, b in ((.7, 2.), (-1.5, 2.)):
    ms = (4, 6, 8, 10); k = {m: kap(m, D, b) for m in ms}; out = []; lag = {m: math.prod((0 - 1 / j) / (1 / m - 1 / j) for j in ms if j != m) for m in ms}
    dev = max(abs((k[m] ** N).sum() / np.trace(np.linalg.matrix_power(trot(N - 1, D, b, m), m)) - 1) for m in ms for N in (2, 3, 4, 6, 8))
    say(dev < 1e-10, f"D = {D}, b = {b}: trace_swap, the same sum read in time and along the ring, m = 4 to 10, N = 2 to 8: largest relative difference {dev:.0e}")
    for N in (2, 3, 4, 6, 8):
        z = np.exp(-b * energy(N - 1, D)).sum(); a = sum(lag[m] * (k[m] ** N).sum() for m in ms); out.append(a / z - 1)
    say(max(map(abs, out)) < .01 and all(x[abs(x).argmax()] > 0 for x in k.values()), f"D = {D}, b = {b}: limit against Tr exp(-b H_N), relative differences for N = 2, 3, 4, 6, 8: " + " ".join(f"{x:+.4f}" for x in out))
kk = 2 * (kap(10, .7, 2., False) ** 4).sum() - (kap(5, .7, 2., False) ** 4).sum(); say(abs(kk / np.exp(-2 * energy(3, .7)).sum() - 1) > .2, "changed version noticed: histories without the neighbour rule")
print("E. TwoTraces and OneTraces on real rings (L - 2, L, L + 1 atoms), and the conclusion on the ring of 2L = 16 atoms")
def Z(b, e): return float(np.exp(-b * (e - e[0])).sum()), -b * e[0]
def lz(b, e): z, s = Z(b, e); return math.log(z) + s
def numbers(D, L, b):
    e = {N: energy(N - 1, D) for N in (L - 2, L, L + 1)}; l = lambda k, N: lz(k * b, e[N]); H = L // 2
    eta = math.exp(l(1, L + 1) + l(1, L - 2) / 2 - 1.5 * l(1, L)); pi = math.exp((H - 1) * l(1, L) - H * l(1, L - 2)); W = (1 + eta) / 2
    one = None
    one = (1 - pi, 1 - math.exp((H + 1) * l(2, L) - 4 * l(1, L) - H * l(2, L - 2)) / ((1 + min(eta, 1.) ** 2) / 2) ** 2)       # eta = 1 is always allowed
    two = None
    if eta < 1:
        u = max((1 - pi - 2 * pi * (1 - pi)) / (pi * (1 - pi)), (1 - pi - 2 * W * (1 - W)) / (pi * (1 - W))); d = max(0, 1 - (pi - W * W) / (W * (1 - W)))
        two = (u, d, 2 * math.exp(l(2, L) - 2 * l(1, L)) - 1, 2 * math.exp(l(4, L) - 2 * l(2, L)) - 1, 1 - 8 * math.exp((H + 1) * l(2, L) - 4 * l(1, L) - H * l(2, L - 2)) / (1 + eta ** 2) ** 2)
        if not W < 1 - u: two = None
    return one, two
def best(D, L, which):
    r = [(max(x[which]), b) for b in np.geomspace(.5, 30, 40) for x in [numbers(D, L, b)] if x[which]]
    return min(r, default=(9., 0.))
for D in (3., 5., 20.):
    m, b = best(D, 8, 1); e = energy(15, D); g = .4 if m <= 3e-3 else 1 / 40
    say(m <= 4.2e-3 and e[2] - e[1] >= g / b and e[1] - e[0] <= math.exp(-g * 16 / 32) / (8 * b) + 1e-9, f"two levels, D = {D:g}, L = 8, b = {b:.2f}: largest of the five numbers {m:.1e}; N = 16: E_2 - E_1 = {e[2]-e[1]:.3f} >= {g/b:.3f}, E_1 - E_0 = {e[1]-e[0]:.1e}")
for D in (-1., -3., -12.):
    m, b = best(D, 8, 0); e = energy(15, D)
    say(m <= .1 and e[1] - e[0] >= .6 / b, f"one level, D = {D:g}, L = 8, b = {b:.2f}: larger of p, q {m:.1e}; N = 16: E_1 - E_0 = {e[1]-e[0]:.3f} >= {.6/b:.3f}")
say(best(.655, 8, 1)[0] > 4.2e-3 and best(.655, 8, 0)[0] > .1, "refused, as it must be: D = 0.655 by both rules")
say(best(-1., 8, 1)[0] > 4.2e-3, "refused: D = -1 by the rule for two levels"); say(best(3., 8, 0)[0] > .1, "refused: D = 3 by the rule for one level")
import resource
print(f"RESULT formal: wrong {bad} {'OK' if not bad else 'FAIL'}   (peak memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10):.0f} MB)")
sys.exit(bad != 0)
