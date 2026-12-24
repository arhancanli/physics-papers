"""Numbers of the section 'Each hypothesis is needed'.  Floating point.
 1. A ring of four sites with two electrons (one spin direction), hopping 1, flux t: lowest energy e(t) = -2 sqrt 2 cos((pi - |t|)/4), |t| <= pi, compared with diagonalisation.
 2. Half-filled electrons with two spins on the cubic lattice, hopping 1: energy per site without field and with flux pi through every square, by diagonalisation of an
    L^3 torus and by the momentum sums; the value of g^2 above which the state with B = pi on every plaquette has less total energy than every state with B = 0 (h = 0).
 3. The lowest eigenvalue of Delta_A for flux pi: 6 - 2 sqrt 3."""
import numpy as np
PI = np.pi
def ring(t):
    H = np.zeros((4, 4), complex)
    for j in range(4): H[j, (j+1) % 4] -= np.exp(1j*t/4); H[(j+1) % 4, j] -= np.exp(-1j*t/4)
    return np.linalg.eigvalsh(H)[:2].sum()
ts = np.linspace(-PI, PI, 201); err = max(abs(ring(t)+2*np.sqrt(2)*np.cos((PI-abs(t))/4)) for t in ts); print('ring: largest difference %.1e, e(0) = %.6f, e(pi) = %.6f' % (err, ring(0), ring(PI))); assert err < 1e-12
def hop(L, pi_flux):
    """matrix of the hopping of one particle, A in {0, pi}: signs s1 = 1, s2 = (-1)^x1, s3 = (-1)^(x1+x2)"""
    N = L**3; ix = np.arange(N).reshape(L, L, L); x = np.indices((L, L, L)); T = np.zeros((N, N))
    for d in range(3):
        s = np.ones((L, L, L)) if not pi_flux else (-1.)**x[:d].sum(0)*np.ones((L, L, L)); j = np.roll(ix, -1, axis=d)
        T[ix.ravel(), j.ravel()] += s.ravel(); T[j.ravel(), ix.ravel()] += s.ravel()
    return T, ix
L = 6
for f in (False, True):
    T, ix = hop(L, f); w = np.linalg.eigvalsh(T); S = T/1.
    # product of the signs around every plaquette
    pr = set()
    for a in range(3):
        for b in range(a+1, 3):
            j = np.roll(ix, -1, axis=a); k = np.roll(ix, -1, axis=b); m = np.roll(j, -1, axis=b); pr |= set(np.sign(S[ix, j]*S[j, m]*S[m, k]*S[k, ix]).ravel())
    k = 2*PI*np.arange(L)/L; c = np.cos(np.stack(np.meshgrid(k, k, k)))
    if f: e = -2*np.sqrt((c**2).sum(0)).mean()   # periodic signs: every momentum of the reduced zone, both bands
    else: e = -np.abs(2*c.sum(0)).mean()
    print(f'L={L}, flux {"pi" if f else "0 "}: products of the signs {sorted(pr)}, energy per site and two spins: {-np.abs(w).sum()/L**3:.6f} (matrix), {e:.6f} (momenta); largest eigenvalue of the hopping {w[-1]:.6f}, lowest of Delta {6-w[-1]:.6f}')
    assert abs(-np.abs(w).sum()/L**3-e) < 1e-9
def dens(n, off):
    k = 2*PI*(np.arange(n)+off)/n; c1 = np.cos(k)[:, None]; c2 = np.cos(k)[None, :]; e0 = ep = 0.
    for x in np.cos(k): u = c1+c2+x; e0 -= np.abs(2*u).mean()/n; ep -= 2*np.sqrt(c1**2+c2**2+x*x).mean()/n
    return e0, ep
for n in (64, 128, 256): print('n = %d: e(0) = %.5f, e(pi) = %.5f' % ((n,)+dens(n, .5)))
e0, ep = dens(256, .5); print('gain per site %.4f; field energy 3 pi^2/(2 g^2) per site; the field wins for g^2 > %.2f' % (e0-ep, 3*PI**2/2/(e0-ep)))
print('Delta at flux pi: lowest eigenvalue 6 - 2 sqrt 3 = %.6f' % (6-2*np.sqrt(3)))
assert ep < e0-.3
print('RESULT examples OK')
