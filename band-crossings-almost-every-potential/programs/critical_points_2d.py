#!/usr/bin/env python3
"""Two dimensions, floating point. H(k) = |k+G|^2 + V, plane waves cut by |k+G|^2 <= CUT (so the bands are periodic in k).
Critical points of each band are searched by Newton steps from a grid of starts; the search is accepted only when the
sum of sign det Hess over all points found is 0, the Euler number of the torus. Then: smallest |det Hess|, smallest
distance of two critical energies that do not belong to k and -k, smallest distance of neighbouring bands.
Controls: an even potential (bands touch), a product potential (bands touch), one tuned parameter (a Hessian becomes singular)."""
import sys, numpy as np, resource
B = np.array([[1.0, 0.0], [0.31, 0.93]])          # rows: basis of the dual lattice
CUT = 25.0
R = range(-8, 9)
ALL = np.array([(i, j) for i in R for j in R])
ALL = ALL[((ALL @ B)**2).sum(1) <= (np.sqrt(CUT) + 1.0)**2]
IDX = {tuple(g): i for i, g in enumerate(ALL)}
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (1e6 if sys.platform == 'darwin' else 1e3)
    if m > 280: print('memory limit'); sys.exit(3)
    return m
def potential(coef):
    n = len(ALL); M = np.zeros((n, n), complex)
    for g, c in coef.items():
        for s, cc in ((1, c), (-1, np.conj(c))):
            for i, a in enumerate(ALL):
                j = IDX.get((a[0] + s*g[0], a[1] + s*g[1]))
                if j is not None: M[j, i] += cc
    return M
def reduce(k):
    t = k @ np.linalg.inv(B); return (t - np.round(t)) @ B
def solve(VM, k):
    """energies, gradient and Hessian of all bands kept, k of shape (m,2)"""
    k = reduce(k); p = k[:, None, :] + (ALL @ B)[None]
    e = (p**2).sum(2); off = e > CUT
    H = np.repeat(VM[None], len(k), 0)
    H[np.repeat(off[:, :, None], len(ALL), 2)] = 0; H[np.repeat(off[:, None, :], len(ALL), 1)] = 0
    i = np.arange(len(ALL)); H[:, i, i] += np.where(off, 1e4 + i, e)
    w, U = np.linalg.eigh(H); return w, U, p
def jet(w, U, p, n):
    u = U[:, :, n]; D = 2*np.einsum('mgj,mga,mg->mja', U.conj(), p, u)
    g = D[:, n, :].real; de = w[:, n][:, None] - w; de[:, n] = 1.0
    f = 1/de; f[:, n] = 0
    Hs = 2*np.eye(2)[None] + 2*np.einsum('mja,mj,mjb->mab', D.conj(), f, D).real
    return w[:, n], g, Hs
def critical(VM, n, m=18, shift=0.0):
    s = (np.arange(m) + shift)/m; T = np.array([(a, b) for a in s for b in s if b <= 0.5 + 1e-9]) @ B
    done = []
    sym = np.array([(0, 0), (.5, 0), (0, .5), (.5, .5)]) @ B
    for part in np.array_split(T, max(1, len(T)//60)):
        k = part.copy()
        for it in range(40):
            E, g, Hs = jet(*solve(VM, k), n)
            ok = np.linalg.norm(g, axis=1) < 1e-10
            st = -np.linalg.solve(Hs + 1e-13*np.eye(2), g[:, :, None])[:, :, 0]
            L = np.linalg.norm(st, axis=1); st *= np.minimum(1, 0.07/np.maximum(L, 1e-30))[:, None]
            k = np.where(ok[:, None], k, k + st)
            if ok.all(): break
        E, g, Hs = jet(*solve(VM, k), n)
        for a in range(len(k)):
            if np.linalg.norm(g[a]) < 1e-8: done += [(k[a], E[a], np.linalg.det(Hs[a])), (-k[a], E[a], np.linalg.det(Hs[a]))]
    E, g, Hs = jet(*solve(VM, sym), n)
    done += [(sym[a], E[a], np.linalg.det(Hs[a])) for a in range(4)]
    out = []
    for k, E0, d in done:
        if all(np.linalg.norm(reduce((k - q[0])[None])) > 1e-5 for q in out): out.append((k, E0, d))
    return out
def gapmin(VM, n, m=40):
    from scipy.optimize import minimize
    s = np.arange(m)/m; T = np.array([(a, b) for a in s for b in s if b <= 0.5]) @ B; gp = []
    for part in np.array_split(T, len(T)//60): w = solve(VM, part)[0]; gp += list(w[:, n+1] - w[:, n])
    best = 9
    for a in np.argsort(gp)[:4]:
        r = minimize(lambda x: (lambda w: w[0, n+1] - w[0, n])(solve(VM, x[None])[0]), T[a], method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-13, maxiter=260))
        best = min(best, r.fun)
    return best
GS = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1)]
def rnd(seed):
    r = np.random.default_rng(seed); return {g: 0.22*(r.normal() + 1j*r.normal())/(1 + 0.4*(g[0]**2 + g[1]**2)) for g in GS}
if __name__ == '__main__':
    bad = 0; worst = 9; sep = 9
    for seed in (1, 2, 3):
        VM = potential(rnd(seed)); allE = []
        for n in range(4):
            for m, sh in ((18, .0), (26, .37), (36, .21)):
                c = critical(VM, n, m, sh); chi = int(sum(np.sign(q[2]) for q in c))
                if chi == 0: break
            md = min(abs(q[2]) for q in c); worst = min(worst, md); bad += chi != 0 or len(c) % 2 or len(c) < 4
            allE += [(q[1], n, q[0]) for q in c]
            print(f'crystal {seed} band {n+1}: {len(c):2d} critical points, Euler sum {chi:+d}, smallest |det Hess| {md:.4f}', flush=True)
        for a in range(len(allE)):
            for b in range(a):
                same = allE[a][1] == allE[b][1] and np.linalg.norm(reduce((allE[a][2] + allE[b][2])[None])) < 1e-4
                if not same: sep = min(sep, abs(allE[a][0] - allE[b][0]))
        print(f'crystal {seed}: smallest distance of neighbouring bands 1-2, 2-3, 3-4:', ' '.join(f'{gapmin(VM, n):.5f}' for n in range(3)))
    print(f'smallest |det Hess| {worst:.4f}, smallest distance of two different critical energies {sep:.6f}'); bad += sep < 1e-7
    ev = {g: c.real for g, c in rnd(2).items()}; g1 = [gapmin(potential(ev), n) for n in range(3)]
    B[:] = np.eye(2); ALL = np.array([(i, j) for i in R for j in R]); ALL = ALL[(ALL**2).sum(1) <= 36]; IDX = {tuple(g): i for i, g in enumerate(ALL)}
    g2 = [gapmin(potential({(1, 0): .2 + .1j, (0, 1): .15 - .2j}), n) for n in range(3)]
    print('CONTROL even potential, distances of bands:', ' '.join(f'{x:.1e}' for x in g1)); print('CONTROL product potential, distances of bands:', ' '.join(f'{x:.1e}' for x in g2))
    bad += min(g1) > 1e-7; bad += min(g2) > 1e-7
    B[:] = [[1, 0], [.31, .93]]; ALL = np.array([(i, j) for i in R for j in R]); ALL = ALL[((ALL @ B)**2).sum(1) <= 36]; IDX = {tuple(g): i for i, g in enumerate(ALL)}
    a, b = potential(rnd(1)), potential(rnd(2)); found = 0
    for n in range(4):
        for s in ((0, 0), (.5, 0), (0, .5), (.5, .5)):
            k = (np.array([s]) @ B); f = lambda t: np.linalg.det(jet(*solve((1-t)*a + t*b, k), n)[2][0]); ts = np.linspace(0, 1, 41); v = [f(t) for t in ts]
            for i in range(40):
                if v[i]*v[i+1] < 0 and abs(v[i]) + abs(v[i+1]) < 3 and not found:
                    lo, hi = ts[i], ts[i+1]
                    for _ in range(45): mid = (lo+hi)/2; lo, hi = (mid, hi) if f(mid)*f(lo) > 0 else (lo, mid)
                    if abs(f(lo)) < 1e-6: found = 1; print(f'CONTROL one tuned parameter: band {n+1}, symmetric k {s}, det Hess = {f(lo):.1e} at t = {lo:.9f}; at t -+ 0.01: {f(lo-.01):+.4f} {f(lo+.01):+.4f}')
    bad += not found
    print(f'peak memory {peak():.0f} MB'); print('PASSED' if not bad else 'FAILED'); sys.exit(bool(bad))
