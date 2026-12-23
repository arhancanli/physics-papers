# Tests of Section 7 (half turns) and of Proposition 1.5 (what M(R) is).  Part A uses exact integers; B and C are floating point.
import sys
from math import comb
import numpy as np
from scipy.optimize import minimize
rng = np.random.default_rng(5); bad = []
def check(name, good):
    if not good: bad.append(name)
    return "ok" if good else "VIOLATED"
# A. Lemma 7.1: number of closed walks of 2n steps on the torus, weighted with the signs chi, is at most the number on Z^d.
def walks(L, d, signs, nmax):        # signs[i] = -1: antiperiodic in direction i; dynamic programming on the torus
    a = {(0,)*d: 1}; out = [1]
    for step in range(1, 2*nmax + 1):
        b = {}
        for z, w in a.items():
            for i in range(d):
                for e in (1, -1):
                    c = z[i] + e; g = w
                    if c == L or c == -1: c %= L; g = w*signs[i]
                    y = z[:i] + (c,) + z[i+1:]; b[y] = b.get(y, 0) + g
        a = b
        if step % 2 == 0: out.append(a.get((0,)*d, 0))
    return out
free = {2: [comb(2*n, n)**2 for n in range(61)], 3: [sum(comb(2*n, 2*k)*comb(2*n-2*k, n-k)*comb(2*k, k)**2 for k in range(n+1)) for n in range(61)]}
for d, L, nmax, S in ((2, 4, 60, ((1, -1), (-1, -1))), (2, 6, 60, ((1, -1), (-1, -1))), (2, 10, 60, ((1, -1), (-1, -1))), (3, 4, 40, ((1, -1, -1),))):
    for s in S:
        w = walks(L, d, s, nmax); r = max(w[n]/free[d][n] for n in range(L//2, nmax + 1))
        sq = (d, s) != (2, (1, -1)) or all(int(round(abs(v)**.5))**2 == v or v > 2**100 for v in w)      # (7.3): a square for signs (+,-)
        print(f"A. d={d} L={L} signs {s}: closed walks on the torus / on Z^d, largest ratio for L/2 <= n <= {nmax}: {r:.4f}  {check('A', all(w[n] <= free[d][n] for n in range(nmax+1)) and sq)}")
# B. Tr phi(Delta_R)/(3V) against Y_d for the half turns
Yd = {2: .6966019, 3: .47221}
for d in (2, 3):
    row = []
    for L in ((4, 6, 8, 16, 32, 64, 128) if d == 2 else (4, 6, 8, 16, 32, 64)):
        t = 0
        for i in range(d if d == 3 else 3):
            half = [0 if (j == i) else 1 for j in range(d)] if d == 3 else [(0, 1), (1, 0), (1, 1)][i]
            ks = [2 - 2*np.cos(2*np.pi*(np.arange(L) + h/2)/L) for h in half]
            e = ks[0][:, None] + ks[1][None, :] if d == 2 else ks[0][:, None, None] + ks[1][None, :, None] + ks[2][None, None, :]
            t += np.sqrt(2*d/(e*(4*d - e))).mean()/3
        row.append(t)
    print(f"B. d={d}: Tr phi/(3V) = " + ", ".join(f"{t:.4f}" for t in row) + f"; Y_{d} = {Yd[d]:.4f}  {check('B', max(row) < Yd[d])}")
# B2. The equations of Section 7.3 integrated numerically: order of the strengths, and gain minus costs against the closed form (7.11)
for d in (2, 3):
    for S in (1., 1.5):
        out = []
        for L in (4, 6, 12, 24):
            j0 = 2/3*S*(2*d*S + 1); nu = 1.5*np.sqrt(j0)*Yd[d]/(S*(S+1)); mu = np.sqrt(j0)/2; l1 = (d-1)*(2 - 2*np.cos(np.pi/L)); e = []
            for i in range(3):
                hs = [0 if j == i else 1 for j in range(d)]; ks = [2 - 2*np.cos(2*np.pi*(np.arange(L) + h/2)/L) for h in hs]
                e.append((ks[0][:, None] + ks[1][None, :] if d == 2 else ks[0][:, None, None] + ks[1][None, :, None] + ks[2][None, None, :]).ravel())
            z = lambda t: np.array([l1/2*np.sqrt((2*d - t*l1)/((2*d - t*l1)**2 - (2*d - x)**2)).mean() for x in e])
            N = 400; ds = (1 - nu**2)/N; pi = np.ones(3); tot = 0; order = True
            for n in range(N):
                za, zb = z(n*ds), z((n + .5)*ds); m = pi**2*za/mu; mid = pi*(1 - ds/2*(m.sum() - m)/8); m = mid**2*zb/mu
                order &= za[2] <= za[0]*(1 + 1e-12) and zb[2] <= zb[0]*(1 + 1e-12) and m[2] <= m[0]*(1 + 1e-12)
                tot += ds*(S*(S+1)/2*l1*(mid**2).min() - mu/2*zb.sum() - ((4*d*S*S + S)*m[0] + S*m[2])/8); pi = pi - ds*mid*(m.sum() - m)/8
            form = S*(S+1)/2*l1*(1 - nu)**2*(1 - (1 + nu)*l1*Yd[d]/np.sqrt(j0)); out.append((L, tot/l1, form/l1, order and tot >= form))
        print(f"B2. d={d} S={S}: (gain - costs)/(l_1 V) and closed form: " + ", ".join(f"L={L} {a:.4f} >= {b:.4f}" for L, a, b, _ in out) + f"  {check('B2', all(o[3] for o in out))}", flush=True)
# C. M(R) (copies K = 6, with a dual certificate) against the energy of three-component unit vectors (K = 1)
def bonds(L, kind):
    X, Y, D = [], [], []
    for i in range(L):
        for k in range(L):
            for dr in (0, 1):
                y = ((i + 1) % L)*L + k if dr == 0 else i*L + (k + 1) % L; w0, w1 = dr == 0 and i == L - 1, dr == 1 and k == L - 1
                if kind == "half turns": c = np.ones(3)*([1, -1, -1.] if w0 else 1)*([-1, 1, -1.] if w1 else 1)
                else: s, t = (-1. if w0 else 1.), ((-1.)**i if dr == 1 else 1.); c = np.array([s, t, s*t])
                X.append(i*L + k); Y.append(y); D.append(c)
    return np.array(X), np.array(Y), np.array(D)
def energy(L, bd, K, starts):
    X, Y, D = bd; V = L*L; best = (1e9, None)
    def fg(z):
        z = z.reshape(V, 3, K); r = np.sqrt((z**2).sum((1, 2)))[:, None, None]; v = z/r; df = v[X] - D[:, :, None]*v[Y]
        g = np.zeros_like(v); np.add.at(g, X, 2*df); np.add.at(g, Y, -2*D[:, :, None]*df)
        return (df**2).sum(), ((g - v*(g*v).sum((1, 2))[:, None, None])/r).ravel()
    for z in starts:
        o = minimize(fg, z.ravel(), jac=True, method="L-BFGS-B", options=dict(maxiter=4000, maxfun=8000, ftol=1e-15, gtol=1e-9))
        if o.fun < best[0]: v = o.x.reshape(V, 3, K); best = (o.fun, v/np.sqrt((v**2).sum((1, 2)))[:, None, None])
    return best
for kind in ("half turns", "flux field (1.15)"):
    for L in (4, 6, 8, 10):
        X, Y, D = bd = bonds(L, kind); V = L*L; i, k = np.arange(V)//L, np.arange(V) % L
        st = [rng.normal(size=(V, 3, 1)) for _ in range(8)]
        if kind == "half turns":
            for w in (.6, 1., 1.5): st.append(np.stack([np.cos(np.pi*(k + .5)/L), w*np.sin(np.pi*(k + .5)/L)*np.cos(np.pi*(i + .5)/L), np.sin(np.pi*(k + .5)/L)*np.sin(np.pi*(i + .5)/L)], 1)[:, :, None] + .01*rng.normal(size=(V, 3, 1)))
        else: st.append(np.stack([np.cos(np.pi*(i + .5)/L), .3*np.ones(V), .3*np.ones(V)], 1)[:, :, None] + .05*rng.normal(size=(V, 3, 1)))
        e3, _ = energy(L, bd, 1, st); eM, v = energy(L, bd, 6, [rng.normal(size=(V, 3, 6)) for _ in range(3)])
        M = np.zeros((3*V, 3*V))
        for x, y, c in zip(X, Y, D):
            for a in range(3): M[3*x+a, 3*x+a] += 1; M[3*y+a, 3*y+a] += 1; M[3*x+a, 3*y+a] -= c[a]; M[3*y+a, 3*x+a] -= c[a]
        w = v.reshape(3*V, -1); W = ((M @ w)*w).reshape(V, -1).sum(1); W = W + np.linalg.eigvalsh(M - np.diag(np.repeat(W, 3)))[0]; l1V = np.linalg.eigvalsh(M)[0]*V
        good = W.min() > -1e-6 and abs(W.sum() - eM) < 1e-3 and eM <= e3 + 1e-9 and (kind == "half turns" or e3 >= 2*L)
        print(f"C. {kind} L={L}: l_1 V = {l1V:.4f}, M(R) in [{W.sum():.4f}, {eM:.4f}], three-component energy found {e3:.4f}, ratio {e3/eM:.3f}  {check('C', good)}", flush=True)
print("RESULT", "ok" if not bad else "FAILED " + " ".join(bad)); sys.exit(1 if bad else 0)
