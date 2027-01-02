"""Harmonic springs (x-a)^2, energies in units J = 2 alpha^2/K, two electrons out: energy against the distance of the two kinks on ONE ring.
Floating point, no theorem. Needs numpy and scipy."""
import os, sys, resource
import numpy as np
from scipy.optimize import minimize
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from identity import Par
def f(x, a, s):
    L = len(x); n = L//2; H = np.zeros((L, L)); i = np.arange(L-1); H[i, i+1] = -x[:-1]; H[i+1, i] = -x[:-1]; H[L-1, 0] = H[0, L-1] = -s*x[-1]
    e, U = np.linalg.eigh(H); V = U[:, :n-1]; r = np.sum(V*np.roll(V, -1, 0), 1); r[-1] *= s
    return np.sum((x-a)**2)+2*e[:n-1].sum(), 2*(x-a)-4*r, U[:, n-1:n+1], e
def dist(x, a, s):
    L = len(x); U = f(x, a, s)[2]; w = np.sum(U*U, 1); j = np.arange(L); z = np.exp(2j*np.pi*j/L)
    p, q = (np.angle(np.sum((w*z)[k::2]))*L/2/np.pi for k in (0, 1)); return min((p-q) % L, (q-p) % L)
def run(a, L, ds, moves=False):
    s = 1 if (L//2) % 2 else -1; out = []
    g = np.linspace(.3, 3, 4000); k = (np.arange(400)+.5)*np.pi/400; best = min(((u-a)**2+(v-a)**2-2*np.mean(np.sqrt(u*u+v*v+2*u*v*np.cos(k))), u, v) for u in np.linspace(.6, 2.6, 81) for v in np.linspace(0, 1.6, 65) if v < u); X, Y = best[1:]
    for d in ds:                                                       # sites 0 and d are the centres, both with two strong bonds (two weak ones: a saddle)
        x = np.array([X if (j % 2 == 0) == (j < d) else Y for j in range(L)]); x[[0, d-1, d, L-1]] = .7*X+.3*Y
        fun = lambda t: f(t, a, s)[:2]
        for _ in range(4): x = minimize(fun, x, jac=True, method="L-BFGS-B", options=dict(maxiter=20000, maxfun=30000, ftol=1e-18, gtol=1e-12, maxcor=40)).x
        for _ in range(0 if moves else 3):                             # Newton steps with a numerical matrix of second derivatives
            G = np.array([(fun(x+1e-5*e)[1]-fun(x-1e-5*e)[1])/2e-5 for e in np.eye(L)]); G = (G+G.T)/2; x = x-np.linalg.solve(G, fun(x)[1])
        E, g = fun(x); low = np.linalg.eigvalsh(G)[0] if not moves else float("nan"); out.append((d, dist(x, a, s), E, abs(g).max(), low))
    ref = out[-1][2]; print(f"a = {a}, ring of {L}, dimer pattern about {X:.3f} {Y:.3f}")
    for d, dd, E, g, low in out: print(f"   start {d:3d}  end {dd:6.2f}  energy - last {E-ref:+.3e}  gradient {g:.0e}  lowest curvature {low:.2e}", flush=True)
    if not moves:                                                      # does a random start find anything lower?
        rng = np.random.default_rng(5); r = []
        for _ in range(40):
            z = minimize(fun, (X+Y)/2+rng.normal(0, .3, L), jac=True, method="L-BFGS-B", options=dict(maxiter=20000, maxfun=30000, ftol=1e-18, gtol=1e-11, maxcor=40)); r.append((z.fun, dist(z.x, a, s)))
        r.sort(); print("   40 random starts, lowest three:", ", ".join(f"{u-ref:+.3e} at distance {v:.2f}" for u, v in r[:3]))
    return out
if __name__ == "__main__":
    A = run(.1, 42, (7, 9, 11, 13, 15, 21)); B = run(.2, 42, (11, 13, 15, 17, 21)); run(.95, 62, (11, 31), True)
    def odd(L, a=.95, al=0):                                           # half filling, ring of L = 61 (one kink) and 62 (none): energy of a kink over half the gap
        s = 1 if L % 4 == 2 else -1
        def g(x):
            H = np.zeros((L, L)); i = np.arange(L-1); H[i, i+1] = H[i+1, i] = -x[:-1]; H[L-1, 0] = H[0, L-1] = -s*x[-1]; e, U = np.linalg.eigh(H); f = np.zeros(L); f[:L//2] = 2; f[L//2] = L % 2
            r = np.sum((U*f)*np.roll(U, -1, 0), 1); r[-1] *= s; return np.sum((x-a)**2)+e@f, 2*(x-a)-2*r
        m = min((minimize(g, 1.55+.2*np.cos(np.pi*np.arange(L))+np.random.default_rng(k).normal(0, .05, L), jac=True, method="L-BFGS-B", options=dict(maxiter=20000, maxfun=30000, ftol=1e-17, gtol=1e-10)) for k in range(3)), key=lambda r: r.fun); return m.fun, m.x
    (e1, _), (e2, x) = odd(61), odd(62); hi, lo = x.max(), x.min(); print(f"a = 0.95: hoppings {hi:.4f} {lo:.4f}, half gap / half width {(hi-lo)/(hi+lo):.4f}; kink energy / half gap {(e1-61/62*e2)/(hi-lo):.4f} (rings of 61 and 62)")
    q = Par(hi-lo, hi+lo); print(f"          exponential springs at the same hoppings: {q.Ek()/(hi-lo):.4f}")
    ok = A[2][2] < A[-1][2]-1e-8 and B[2][2] < B[-1][2]-1e-8
    print("peak MB", round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("harmonic.py:", "ALL OK" if ok else "WRONG"); sys.exit(not ok)
