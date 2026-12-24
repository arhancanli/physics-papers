# Test of the steps of Lemma 4.2 on a 4x4x4 lattice with random SU(3) links (H = 5 of the 6 matchings, c = the sixth), double precision:
# D_c^2 = -1, |<v,Kv>| <= c <v,Bv>, mean of D_c X D_c, mean of Tr Y^2 and its bound, and the traces behind 3 mu_c = 3 ln M + 12/M^2 - 90/M^4.
import numpy as np, itertools, sys
rng = np.random.default_rng(7); L = 4; S = list(itertools.product(range(L), repeat=3)); I = {s: i for i, s in enumerate(S)}; n = len(S)
def haar(k):
    z = (rng.normal(size=(k, 3, 3)) + 1j * rng.normal(size=(k, 3, 3))) / np.sqrt(2); q, r = np.linalg.qr(z); d = np.einsum('nii->ni', r); q = q * (d / abs(d))[:, None, :]
    q[:, :, 0] /= np.linalg.det(q)[:, None]; return q
def D(match):                                          # match: list of (direction, parity)
    A = np.zeros((n, 3, n, 3), complex)
    for i, p in match:
        U = haar(n)
        for s in S:
            if s[i] % 2 != p: continue
            t = list(s); t[i] = (t[i] + 1) % L; e = (-1.)**sum(s[:i]) * (-1. if s[i] == L - 1 else 1.); a, b = I[s], I[tuple(t)]
            A[a, :, b, :] = e * U[a]; A[b, :, a, :] = -e * U[a].conj().T
    return A.reshape(3*n, 3*n)
allm = [(i, p) for i in range(3) for p in range(2)]; H, c = allm[:5], allm[5:]; bad = []
def check(name, x, y, tol): print('%-58s %.6f  %.6f' % (name, x, y)); bad.append(abs(x - y) > tol)
DH = D(H); h = (-DH @ DH); h = (h + h.conj().T) / 2; d = 5
check('mean diagonal entry of h, d', np.trace(h).real / (3*n), d, 1e-10)
tr2 = []
for _ in range(60): A = D(allm); hh = A @ A; tr2.append(np.sum(abs(hh)**2) / n)
check('mean of Tr h^2 per site, 3(D^2 + D(D-1)) with D = 6', np.mean(tr2), 198, 5 * np.std(tr2) / np.sqrt(60))
for M in (1., 3., 6.):
    w, V = np.linalg.eigh(h); B = M*M + 1 + w; f = lambda g: (V * g) @ V.conj().T; R = f(1 / B); Rm = f(B**-.5); cc = (M*M + 1)**-.5; y2 = []; worst = 0; lin = []
    for _ in range(60):
        Dc = D(c); assert np.allclose(Dc @ Dc, -np.eye(3*n)); Y = -Rm @ (DH @ Dc + Dc @ DH) @ Rm; e = np.linalg.eigvalsh((Y + Y.conj().T) / 2); worst = max(worst, abs(e).max()); y2.append(np.sum(e**2)); lin.append(np.sum(e))
    i, p = c[0]; ex = 0; Rh = f(w / B)
    for s in S:
        t = list(s); t[i] = (t[i] + (1 if s[i] % 2 == p else -1)) % L; a, b = I[s], I[tuple(t)]; tt = lambda X, k: np.trace(X[3*k:3*k+3, 3*k:3*k+3]).real; ex += 2 * tt(Rh, a) * tt(R, b) / 3
    check('M = %g: mean of Tr Y^2 per site, formula' % M, np.mean(y2) / n, ex / n, 5 * np.std(y2) / np.sqrt(60) / n + 1e-9)
    bound = 6 * d / ((M*M + 1 + d) * (M*M + 1)); print('   bound 6d/((M^2+1+d)(M^2+1)) = %.6f; largest |Y| = %.5f, c = %.5f' % (bound, worst, cc)); bad += [ex / n > bound + 1e-12, worst > cc + 1e-12, abs(np.mean(lin)) > 5 * np.std(lin) / np.sqrt(60) + 1e-9]
print('RESULT gain ' + ('FAIL' if any(bad) else 'PASS')); sys.exit(any(bad))
