# Tests of the rotation lemma (Lemma 4.3) with its constants, and of the decoupling of a resonant core on chains of 8 and 9 spins.
# FLOATING POINT; no size within reach of a computer tests the induction over scales.   usage: python decouple.py
import numpy as np, sys, resource
rng = np.random.default_rng(7); ok = True
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10)
    if m > 280: sys.exit('memory stop')
    return m
def test(name, good, text):
    global ok; ok &= bool(good); print(('ok    ' if good else 'FAIL  ') + name + ': ' + text, flush=True); peak()
def control(name, passes, text):
    global ok; ok &= not passes; print('CONTROL ' + name + ': ' + text + (': ACCEPTED' if passes else ': refused'), flush=True)
nm = lambda A: np.linalg.norm(A, 2)
def herm(n): g = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)); g = g + g.conj().T; return g/nm(g)
def rotate(H, lab, sign=1.):                     # one rotation: [A,D] = F, returns exp(-A) H exp(A), A, D, F, separation, exp(A)
    same = lab[:, None] == lab[None, :]; D = np.where(same, H, 0); F = np.where(same, 0, H); V = np.zeros_like(H); d = np.zeros(len(H))
    for b in np.unique(lab):
        ix = np.where(lab == b)[0]; e, v = np.linalg.eigh(H[np.ix_(ix, ix)]); V[np.ix_(ix, ix)] = v; d[ix] = e
    dd = d[:, None] - d[None, :]; sep = np.abs(dd[~same]).min(); dd[same] = 1; A = V @ np.where(same, 0, -(V.conj().T @ F @ V)/dd) @ V.conj().T*sign
    e, v = np.linalg.eigh(1j*A); U = (v*np.exp(-1j*e)) @ v.conj().T; K = U.conj().T @ H @ U; return (K + K.conj().T)/2, A, D, F, sep, U
def blocks(nb, b, gap):
    lab = np.repeat(np.arange(nb), b); c = rng.permutation(nb)*(gap+.5); D = np.zeros((nb*b, nb*b), complex)
    for k in range(nb): D[k*b:(k+1)*b, k*b:(k+1)*b] = c[k]*np.eye(b) + .25*herm(b)
    return lab, D
def lemma(sign, trials):                         # largest ratios of the four quantities of the lemma to their bounds
    r = [0.]*4
    for _ in range(trials):
        nb, b, gap = int(rng.integers(2, 7)), int(rng.integers(1, 5)), 10**rng.uniform(-2, 0); lab, D = blocks(nb, b, gap); same = lab[:, None] == lab[None, :]
        F = np.where(same, 0, herm(nb*b)); F *= gap/(28*nb)*rng.uniform(.1, 1)/nm(F); X = herm(nb*b)*nm(F)*10**rng.uniform(-4, -.3)
        K, A, D0, F0, s0, _ = rotate(D+F, lab, sign); K1, A1, D1, F1, s1, _ = rotate(D+F+X, lab, sign); s = min(s0, s1); e = max(nm(F0), nm(F1)); assert np.pi/2*nb*e/s <= .125
        r[0] = max(r[0], nm(A)/(np.pi/2*nb*nm(F0)/s0)); r[1] = max(r[1], nm(K-D0)/(2*nb*nm(F0)**2/s0)); c = np.trace(X).real/len(X); q = nb*e*nm(X-c*np.eye(len(X)))/s
        r[2] = max(r[2], nm(np.where(same, K1-K, 0)-(D1-D0))/(9*q)); r[3] = max(r[3], nm(np.where(same, 0, K1-K))/(18*q))
    return r
r = lemma(1., 300); test('rotation lemma, 300 random block matrices', max(r) <= 1, 'largest ratios to the four bounds ' + ' '.join('%.3f' % x for x in r))
r = lemma(-1., 40); control('rotation with the wrong sign', max(r) <= 1, 'largest ratios ' + ' '.join('%.1f' % x for x in r))
Z = np.diag([1., -1.]); emb = lambda A, i, m, n: np.kron(np.kron(np.eye(2**i), A), np.eye(2**(n-i-m)))
def chain(n, i0, l, g):              # random fields, on the core fields of size g; random interactions g^m of ranges m = 1..5
    h = rng.uniform(.3, 1., n); h[i0:i0+l] = g*rng.uniform(-1, 1, l)
    H = sum(h[x]*emb(Z, x, 1, n) for x in range(n)).astype(complex)
    for m in range(1, 6):
        for i in range(n-m+1): H += g**m*rng.uniform(.5, 1.)*emb(herm(2**m), i, m, n)
    k = np.arange(2**n); return H, (k >> (n-i0))*2**(n-i0-l) + (k & (2**(n-i0-l)-1))
def decouple(H, lab, steps=5):
    S = np.eye(len(H), dtype=complex); off = []; seps = []
    for s in range(steps+1):
        off.append(nm(np.where(lab[:, None] == lab[None, :], 0, H)))
        if s == steps or off[-1] < 1e-13: return H, S, off, seps
        H, A, D, F, sep, U = rotate(H, lab); seps.append(sep); S = S @ U
for n, i0, l, gs in ((8, 3, 3, (.05, .03, .01)), (8, 0, 3, (.05, .03, .01)), (9, 4, 3, (.03,))):
    for g in gs:
        H, lab = chain(n, i0, l, g); same = lab[:, None] == lab[None, :]; E = np.linalg.eigvalsh(H); K, S, off, sp = decouple(H, lab); Kb = np.where(same, K, 0)
        err = np.abs(np.linalg.eigvalsh(Kb)-E).max(); d = nm(S-np.eye(len(S)))
        test('chain n=%d core %d-%d gamma=%.2f' % (n, i0, i0+l-1, g), off[-1] < 1e-12 and err < 1e-11 and d < .5, 'off-diagonal norms ' + ' '.join('%.1e' % x for x in off) + ', smallest separation %.1e, |S-1| %.2f' % (min(sp), d))
        if n == 8:                               # the matrix t G on the core: spectrum against the block model K + t Phi(G)
            G = emb(herm(2**l), i0, l, n); q = []; z = []
            for t in (1e-4, 1e-5):
                e = np.linalg.eigvalsh(H+t*G); q.append(np.abs(e-np.linalg.eigvalsh(Kb + t*np.where(same, S.conj().T @ G @ S, 0))).max()/t); z.append(np.abs(e-E).max()/t)
            test('  random term t G on the core', max(q) <= 1e-3, 'spectral distance to the block model K + t Phi(G), divided by t: ' + ' '.join('%.1e' % x for x in q))
            if (i0, g) == (3, .03): control('block model without the random term', min(z) <= 1e-3, 'distance divided by t: ' + ' '.join('%.1e' % x for x in z))
H, lab = chain(8, 3, 3, .03); k = np.arange(256)
c = [np.diag(H).real[(k >> 5 == 0) & (k & 3 == j)].mean() for j in (1, 2)]; H -= (c[0]-c[1])/4*(emb(Z, 6, 1, 8)-emb(Z, 7, 1, 8))      # labels ..+- and ..-+ now have the same mean energy
K, S, off, sp = decouple(H, lab); d = nm(S-np.eye(len(S)))
control('two resonant spins outside the core', off[-1] < 1e-12 and d < .5, 'off-diagonal norms ' + ' '.join('%.1e' % x for x in off) + ', |S-1| %.2f' % d)
# the last step of the proof on one block: gap of K_sigma + t Phi_sigma(G) with K_sigma, Phi_sigma from a chain with four almost degenerate levels
n, i0, l = 7, 3, 2; H, lab = chain(n, i0, l, .03); K, S, off, sp = decouple(H, lab); ix = np.where(lab == lab[0])[0]; Ks = K[np.ix_(ix, ix)]; T = S[:, ix].reshape(2**i0, 4, -1, 4)
P = np.einsum('iakx,icky->acxy', T.conj(), T); q = []
for _ in range(20):
    X = rng.normal(size=(5000, 4, 4)) + 1j*rng.normal(size=(5000, 4, 4)); X = (X + np.conj(np.swapaxes(X, 1, 2)))/64
    q.append(np.diff(np.linalg.eigvalsh(Ks/.1 + np.einsum('mac,acxy->mxy', X, P)), axis=1).min(1))
q = np.concatenate(q); ps = np.array([1e-3, 3e-3, 1e-2]); s = np.polyfit(np.log(np.quantile(q, ps)), np.log(ps), 1)[0]
test('gap law inside one label, chain of 7 with core of 2, t = 0.1', 2.5 < s < 3.5, 'exponent %.2f' % s)
print('peak MB %.0f' % peak()); print('RESULT ok' if ok else 'RESULT FAILED'); sys.exit(0 if ok else 1)
