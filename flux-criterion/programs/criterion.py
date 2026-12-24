"""Numbers of the section on the best constant.  s = g^2 a.  Floating point.
  H1(s) = 1/(1/pi + pi/s)                                  the threshold of the main theorem
  H2(s) = sup_r min(r s, h(r)),  h(r) = inf_B B^2 / (2 (B - mu_r(B)/r)),  mu_r(B) = 4 min_j [1 - cos t_j + r sin t_j], t_j = B/4 + j pi/2
  up(s) = the smallest of pi, s and the values of trial fields with one flux quantum in a cell of l x l plaquettes:
          (1/2 pi) min over A and unit vectors psi_x in C^m of  s sum_b |psi_x - e^{i A_b} psi_y|^2 + (1/2) sum_p B_p^2
usage: criterion.py [curve | trial]"""
import sys, numpy as np
PI = np.pi
def H1(s): return 1/(1/PI+PI/s)
def mu(r, B):
    t = B[None, :]/4+PI/2*np.arange(4)[:, None]
    return 4*np.min(1-np.cos(t)+r*np.sin(t), axis=0)
GRID = np.concatenate([np.geomspace(1e-7, 1e-2, 4000), np.linspace(1e-2, 14*PI, 60001)])
def h(r):
    d = GRID-mu(r, GRID)/r
    k = d > 0
    return np.min(GRID[k]**2/(2*d[k])) if k.any() else np.inf
def H2(s, table=[]):
    if not table:
        rs = np.concatenate([np.linspace(.0005, .1, 200), np.linspace(.1, .9999, 1800)])
        table.append((rs, np.array([h(r) for r in rs])))
    rs, hs = table[0]
    v = np.minimum(rs*s, hs); i = int(np.argmax(v)); r0, w = rs[i], 1.5*max(rs[min(i+1, len(rs)-1)]-rs[i], rs[i]-rs[max(i-1, 0)])
    for _ in range(3):
        c = np.clip(np.linspace(r0-w, r0+w, 41), 1e-5, .999999); u = np.array([min(r*s, h(r)) for r in c]); r0 = c[int(np.argmax(u))]; w /= 12
    return u.max(), r0
def energy(z, s, l, m, n):
    """value and gradient; z = (A: 2 l^2 numbers, psi: l^2 vectors of 2m real numbers, normalised here); n = integer part of the flux"""
    A = z[:2*l*l].reshape(2, l, l); p = z[2*l*l:].reshape(2*m, l, l); N = np.sqrt((p**2).sum(0)); u = p/N; psi = u[:m]+1j*u[m:]
    gA = np.zeros_like(A); gp = np.zeros_like(psi); e = 0.
    for d in (0, 1):
        w = np.exp(1j*A[d])*np.roll(psi, -1, axis=d+1); f = psi-w
        e += (np.abs(f)**2).sum(); gp += 2*f; gp += np.roll(-2*np.exp(-1j*A[d])*f, 1, axis=d+1)
        gA[d] = 2*np.real(np.conj(f)*(-1j*w)).sum(0)
    C = A[0]+np.roll(A[1], -1, axis=0)-np.roll(A[0], -1, axis=1)-A[1]+2*PI*n
    g2 = np.stack([C-np.roll(C, 1, axis=1), np.roll(C, 1, axis=0)-C])
    G = np.concatenate([gp.real, gp.imag])*s; G = (G-u*(G*u).sum(0))/N
    return s*e+.5*(C**2).sum(), np.concatenate([(s*gA+g2).ravel(), G.ravel()]), e, C, psi, A
def trial(s, l, m=3, starts=3, seed=1):
    from scipy.optimize import minimize
    rng = np.random.default_rng(seed+1000*l); n = np.zeros((l, l)); n[l//2, l//2] = 1; best = None
    for k in range(starts):
        z = np.concatenate([rng.normal(size=2*l*l)*(.1+.4*k), rng.normal(size=2*m*l*l)])
        r = minimize(lambda z: energy(z, s, l, m, n)[:2], z, jac=True, method='L-BFGS-B', options=dict(maxiter=4000, ftol=1e-13, gtol=1e-8, maxcor=20))
        if best is None or r.fun < best[0]: best = (r.fun, r.x)
    return best[0]/(2*PI), best[1], n
if __name__ == '__main__':
    what = sys.argv[1] if len(sys.argv) > 1 else 'curve'
    if what == 'curve':
        print('s = g^2 a      H1        H2      (r)    min(pi, s)')
        for s in (.01, .1, .3, 1, 2, 3, 5, 7, 10, 15, 20, 30, 50, 100, 300, 1000):
            v, r = H2(s); print(f'{s:8g}  {H1(s):8.4f}  {v:8.4f}  {r:6.4f}  {min(PI, s):8.4f}')
            assert v > H1(s)*(1-1e-9) or s > 1e9, 'H2 below H1'
        print('RESULT curve OK')
    else:
        rng = np.random.default_rng(3); l, m = 3, 2; n = np.zeros((l, l)); n[0, 0] = 1; z = rng.normal(size=2*l*l+2*m*l*l); f, g = energy(z, 1.7, l, m, n)[:2]
        num = np.array([(energy(z+1e-6*e, 1.7, l, m, n)[0]-energy(z-1e-6*e, 1.7, l, m, n)[0])/2e-6 for e in np.eye(len(z))]); print('gradient test %.1e' % np.max(np.abs(num-g))); assert np.max(np.abs(num-g)) < 1e-6
        out = []
        for s in (1, 1.5, 2, 3, 5, 7, 10, 15, 20, 30, 50, 100):
            v = min((trial(s, l)[0], l) for l in ((7, 8, 9, 10) if s < 4 else (5, 6, 7, 8) if s < 9 else (3, 4, 5, 6))); out.append((s, v)); lo = max(H1(s), H2(s)[0]); up = min(v[0], PI, s)
            print(f's={s:5g}  best trial field {v[0]:.4f} (cell {v[1]})   up {up:.4f}   max(H1,H2) {lo:.4f}   up/lower {up/lo:.3f}', flush=True); assert v[0] > lo*(1-1e-6)
        print('RESULT trial OK')
    import resource; print('memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6), file=sys.stderr)
