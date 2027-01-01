#!/usr/bin/env python3
"""Check of the three limits by bilinear finite elements (Galerkin). Every cell has its own 2x2 conductivity tensor.
In this method (I) and (III) hold exactly also on the grid, apart from rounding, so any breach is an error; (II) holds up to the error of the grid."""
import sys, time, resource, platform
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import splu
T0 = time.time(); rng = np.random.default_rng(20270101); BAD = []
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return m / 1048576 if platform.system() == "Darwin" else m / 1024
def guard():
    if peak() > 280: print("STOP: memory"); sys.exit(3)
def check(name, ok, info=""):
    print(("ok    " if ok else "FAIL  ") + name + ("  " + info if info else ""), flush=True)
    if not ok: BAD.append(name)
def must_fail(name, broken, info=""):
    print(("ok    CONTROL refused: " if broken else "FAIL  CONTROL accepted: ") + name + "  " + info, flush=True)
    if not broken: BAD.append(name)

class Film:
    """nx by ny cells of size h; cells with keep=False are cut away."""
    def __init__(s, nx, ny, h, keep=None):
        s.nx, s.ny, s.h = nx, ny, h
        i, j = np.meshgrid(np.arange(nx), np.arange(ny), indexing="ij"); i, j = i.ravel(), j.ravel()
        if keep is not None: k = keep.ravel(); i, j = i[k], j[k]; s.keep = k
        else: s.keep = np.ones(nx * ny, bool)
        n = lambda a, b: a * (ny + 1) + b
        s.c = np.stack([n(i, j), n(i + 1, j), n(i + 1, j + 1), n(i, j + 1)], 1)
        used = np.unique(s.c); s.map = -np.ones((nx + 1) * (ny + 1), int); s.map[used] = np.arange(len(used))
        s.c = s.map[s.c]; s.N = len(used)
        g = .5 - .5 / np.sqrt(3); X = [g, 1 - g]; s.K = np.zeros((2, 2, 4, 4))
        for x in X:
            for y in X:
                D = np.array([[-(1 - y), 1 - y, y, -y], [-(1 - x), -x, x, 1 - x]])
                s.K += .25 * np.einsum("ai,bj->abij", D, D)      # grad v_a  grad u_b, independent of h in two dimensions
        s.r = np.repeat(s.c, 4, 1).ravel(); s.q = np.tile(s.c, (1, 4)).ravel()
    def node(s, i, j): return s.map[np.asarray(i) * (s.ny + 1) + np.asarray(j)]
    def mat(s, S):
        v = np.einsum("nab,abij->nij", S, s.K)
        return sp.csc_matrix((v.ravel(), (s.r, s.q)), (s.N, s.N))
def tens(g, h=0.):
    g = np.asarray(g, float).ravel(); S = np.zeros((len(g), 2, 2)); S[:, 0, 0] = S[:, 1, 1] = g
    h = np.broadcast_to(np.asarray(h, float).ravel(), g.shape); S[:, 0, 1] = h; S[:, 1, 0] = -h; return S
def solve_V(A, groups, volts):
    """equipotential contacts: potentials u for given contact voltages"""
    N = A.shape[0]; u = np.zeros(N); fix = np.zeros(N, bool)
    for g, v in zip(groups, volts): u[g] = v; fix[g] = True
    f = ~fix; B = A[f]; u[f] = splu(B[:, f].tocsc()).solve(-(B[:, fix] @ u[fix])); return u
def two_wire(F, S, g0, g1):
    """G and dG/ds for a uniform increment s of the sheet conductance"""
    A = F.mat(S); u = solve_V(A, [g0, g1], [0., 1.]); w = solve_V(A.T.tocsc(), [g0, g1], [0., 1.])
    one = F.mat(tens(np.ones(len(S)))); return u @ (A @ u), w @ (one @ u)
def patterns(nx, ny, c, kind):
    if kind == 0: m = rng.random((nx, ny)) < rng.uniform(.2, .8)
    elif kind == 1: b = 4; m = np.kron(rng.random((nx // b, ny // b)) < rng.uniform(.2, .8), np.ones((b, b))) > 0
    elif kind == 2: m = np.repeat(rng.random((nx, 1)) < rng.uniform(.3, .7), ny, 1)
    else:
        g = np.exp(rng.random((nx, ny)) * np.log(c)); g[0, 0], g[-1, -1] = 1, c; return g
    m = m.copy(); m[0, 0], m[-1, -1] = True, False; return np.where(m, 1., c)
lim = lambda c: (1 + c)**2 / (4 * c)

print("== LIMIT I: uniform increment of the sheet conductance, two equipotential contacts")
nx, ny = 48, 16; F = Film(nx, ny, 1 / 16); E0, E1 = F.node(np.zeros(17, int), np.arange(17)), F.node(np.full(17, nx), np.arange(17))
for c in (2., 3 + 8**.5, 10.):
    v = []
    for k in range(40):
        G, d = two_wire(F, tens(patterns(nx, ny, c, k % 4)), E0, E1); v.append(3 * d)
    st = np.where(np.arange(nx) % 2 == 0, 1., c)[:, None] * np.ones((1, ny))
    nstar = int(round(nx * 1. / (1 + 1)))                              # equal widths of both kinds: value computed below
    G, d = two_wire(F, tens(st), E0, E1); fs = 3 * d
    # best shares of the stripes: resistances 1 and 1/c with share p of value 1: p = 1/(1+c)
    p = 1 / (1 + c); best = (p + (1 - p) / c**2) / (p + (1 - p) / c)**2
    ns = int(round(p * nx)); s2 = np.full((nx, ny), c); s2[:ns] = 1.; G, d = two_wire(F, tens(s2), E0, E1)
    check(f"c={c:6.3f}: 1 <= F <= {lim(c):.4f} in 40 films", min(v) > 1 - 1e-9 and max(v) < lim(c) + 1e-9, f"range {min(v):.4f} to {max(v):.4f}; stripes {3*d:.4f}; closed form with best share {best:.4f}")
    guard()
c = 10.; must_fail("limit (1+c)/(2 sqrt c) of the self-dual film used for every film", 3 * d > (1 + c) / (2 * c**.5), f"{3*d:.3f} > {(1+c)/(2*c**.5):.3f}")
# finite increments
worst = 0; low = 9; brk = 0
for c in (2., 5.828, 10.):
    for s in (-.5, .5, 3.):
        for k in range(12):
            g = patterns(nx, ny, c, k % 4) if k < 10 else s2 * 0 + np.where(np.arange(nx)[:, None] < round(nx / (1 + c)), 1., c)
            G1, _ = two_wire(F, tens(g), E0, E1); G2, _ = two_wire(F, tens(g + s), E0, E1); f = 3 * (G2 - G1) / s
            a, b = g.min() + min(s, 0), g.max() + min(s, 0); a2, b2 = g.min() + max(s, 0), g.max() + max(s, 0)
            worst = max(worst, f / lim(b / a)); low = min(low, f); brk = max(brk, f / lim(b2 / a2))
check("finite increments -.5, +.5, +3 (smallest local value 1): between 1 and the limit with c of the poorer state", worst < 1 + 1e-9 and low > 1 - 1e-9, f"largest share of the limit {worst:.4f}, smallest F {low:.4f}")
must_fail("finite increments judged with c of the better state", brk > 1.01, f"{brk:.3f} times that limit")
# Hall angle
wu = wl = 0
for c in (2., 5.828):
    for t in (.1, .3):
        for k in range(16):
            g = patterns(nx, ny, c, k % 4); h = g * t * rng.choice([-1, 1], g.shape) if k % 2 else g * t
            G, d = two_wire(F, tens(g, h), E0, E1); f = 3 * d; wu = max(wu, f / (lim(c) * (1 + t * t))); wl = max(wl, (1 - c * t * t) / f)
check("with Hall angle tan = .1, .3: 1 - c t^2 <= F <= (1+t^2)(1+c)^2/(4c)", wu < 1 and wl < 1, f"{wu:.3f} {wl:.3f} of the limits")
# any shape with two contacts: geometry factor from the uniform film
Fq = Film(32, 32, 1 / 32); c1 = Fq.node(np.arange(0, 7), np.zeros(7, int)); c2 = Fq.node(np.full(7, 32), np.arange(20, 27)); wo = 0; lo = 9
ku, _ = two_wire(Fq, tens(np.ones(1024)), c1, c2)
for c in (2., 5.828, 10.):
    for k in range(12):
        G, d = two_wire(Fq, tens(patterns(32, 32, c, k % 4)), c1, c2); wo = max(wo, d / ku / lim(c)); lo = min(lo, d / ku)
check("square with two small contacts on its rim, geometry factor of the uniform square", wo < 1 and lo > 1 - 1e-9, f"{wo:.3f} of the limit, smallest {lo:.4f}"); guard()

print("== LIMIT I with side probes: no such limit (search by flipping patches)")
def four(F, S, one, a, b):
    """a, b = (contact in, contact out); floating contacts are single nodes or small groups tied by a large conductance"""
    A = F.mat(S); n = F.N; f = np.zeros((n, 2))
    for k, (p, q) in enumerate((a, b)): f[p, k] += 1 / len(p); f[q, k] -= 1 / len(q)
    lu = splu(A[1:, 1:].tocsc()); u = np.zeros((n, 2)); u[1:] = lu.solve(f[1:]); R = f.T @ u
    return R, u[:, 0] @ (one @ u[:, 1])
def extreme(F, a, b, c, blk, sweeps, starts=8):
    """best of several starts, each improved by flipping patches; also keeps what the unimproved starts gave"""
    one = F.mat(tens(np.ones(F.nx * F.ny))); geo = four(F, tens(np.ones(F.nx * F.ny)), one, a, b)[0][0, 1]; out = []; raw = []
    bx, by = F.nx // blk, F.ny // blk; r = np.random.default_rng(7)
    def val(m):
        g = np.kron(np.where(m, 1., c), np.ones((blk, blk))); R, N = four(F, tens(g), one, a, b); return geo * N / R[0, 1]**2
    for sign in (1, -1):
        top = None
        for st in range(starts):
            m = r.random((bx, by)) < r.uniform(.2, .8); best = val(m); raw.append(best)
            for sw in range(sweeps):
                old = best
                for q in r.permutation(bx * by):
                    m.flat[q] ^= True; v = val(m)
                    if sign * v > sign * best: best = v
                    else: m.flat[q] ^= True
                if best == old: break
            top = best if top is None or sign * best > sign * top else top
        out.append(top)
    return max(out[0], *raw), min(out[1], *raw)
def probes(d, n=8):
    N = (d + 2) * n; f1 = Film(N, n, 1 / n); al = np.arange(n + 1)
    return f1, (f1.node(np.zeros(n + 1, int), al), f1.node(np.full(n + 1, N), al)), ([int(f1.node(n, n))], [int(f1.node(n + d * n, n))])
for c in (2., 4., 5., 3 + 8**.5):
    for d in (1, 2, 4):
        f1, a, b = probes(d); hi, lo = extreme(f1, a, b, c, 2, 6, 6 if d == 4 else 10); one = f1.mat(tens(np.ones(f1.nx * f1.ny))); geo = four(f1, tens(np.ones(f1.nx * f1.ny)), one, a, b)[0][0, 1]; v = []
        for k in range(100): R, Nn = four(f1, tens(patterns(f1.nx, f1.ny, c, k % 4)), one, a, b); v.append(geo * Nn / R[0, 1]**2)
        print(f"note  side probes {d} W apart, c={c:.2f}: F from {lo:.3f} to {hi:.3f} found by search (two full faces: 1 to {lim(c):.3f}); 100 films without search {min(v):.3f} to {max(v):.3f}", flush=True); guard()
f1 = Film(16, 16, 1 / 16); z = lambda i, j: [int(f1.node(i, j))]
for c in (2., 3 + 8**.5):
    hi, lo = extreme(f1, (z(0, 0), z(16, 0)), (z(0, 16), z(16, 16)), c, 2, 4, 6); print(f"note  square with corner contacts (one grid node each), one reading, c={c:.2f}: F from {lo:.3f} to {hi:.3f} found by search", flush=True)
guard()
must_fail("F >= 1 with contacts at the corners", lo < .99, f"{lo:.3f}")

print("== LIMIT II: nonlocal reading")
k0 = lambda c, W=1.: 4 / W * np.arctan(c**-.5); kt = lambda c, t: k0(c) / (t + (1 + t * t)**.5); ub = lambda kL: 2 / np.expm1(kL)
def strip(F, S, pa, pb):
    A = F.mat(S); n = F.N; f = np.stack([pa, pb], 1); lu = splu(A[1:, 1:].tocsc()); u = np.zeros((n, 2)); u[1:] = lu.solve(f[1:]); R = f.T @ u
    return abs(R[1, 0]) / np.sqrt(R[0, 0] * R[1, 1])
n = 24
def pair(F, i):
    f = np.zeros(F.N); f[F.node(i, 0)] = 1; f[F.node(i, F.ny)] = -1; return f
for t in (0., .3, 1.):
    w = 0; w0 = 0
    for c in (1., 4., 15.3):
        for k in range(12):
            L = (1, 2, 3)[k % 3]; nx = (L + 2) * n; Fs = Film(nx, n, 1 / n)
            g = patterns(nx, n, c, k % 4 if k % 4 != 2 else 0) if k < 9 else np.where((np.arange(n) < n // 4) | (np.arange(n) >= 3 * n // 4), c, 1.)[None, :] * np.ones((nx, 1))
            h = t * g * (rng.choice([-1, 1], g.shape) if k % 2 else 1); r = strip(Fs, tens(g, h), pair(Fs, n), pair(Fs, (L + 1) * n)); w = max(w, r / ub(kt(c, t) * L))
    check(f"|R_NL| <= 2 sqrt(RaRb)/(exp(Lambda L)-1), tan(Hall) up to {t}", w < 1, f"largest share {w:.3f}"); guard()
# nearly reached: layered strip that ends at x=0 and x=L, current with the profile of the slowest mode
for c in (1., 4., 15.3):
    m = 48; k = k0(c); L = int(round(3 / k * m)); Fs = Film(L, m, 1 / m); y = np.arange(m + 1) / m; q = m // 4
    g = np.where((np.arange(m) < q) | (np.arange(m) >= 3 * q), c, 1.)
    th = np.arctan(c**-.5); Y = np.where(y <= .25, np.cos(k * y) , 0.); Y = np.where((y > .25) & (y < .75), -np.cos(th) / np.sin(th) * np.sin(k * (y - .5)), Y); Y = np.where(y >= .75, -np.cos(k * (1 - y)), Y)
    lump = np.zeros(m + 1); lump[:-1] += g / 2 / m; lump[1:] += g / 2 / m; p = lump * Y; p -= p.mean() * (abs(p.sum()) > 1e-12)
    pa = np.zeros(Fs.N); pb = np.zeros(Fs.N); pa[Fs.node(np.zeros(m + 1, int), np.arange(m + 1))] = p; pb[Fs.node(np.full(m + 1, L), np.arange(m + 1))] = p
    r = strip(Fs, tens(np.ones((L, 1)) * g[None, :]), pa, pb); kL = k * L / m
    check(f"good edges, c={c}: ratio {r:.5f}, 1/cosh = {1/np.cosh(kL):.5f}, limit {ub(kL):.5f}", r < ub(kL) and abs(r * np.cosh(kL) - 1) < .01)
    if c > 1: must_fail("rate pi/W of the even strip", r > ub(np.pi * L / m), f"{r:.4f} > {ub(np.pi*L/m):.1e}")
must_fail("constant 1.8 in place of 2", r > .9 * ub(kL), f"{r:.5f} > {.9*ub(kL):.5f}")
# side arms: only the straight stretches count
w = 0
for c in (1., 4., 15.3):
    for k in range(6):
        aw = (3, 6, 12)[k % 3]; n = 24; L = 3 * n; nx = L + 2 * n; keep = np.zeros((nx, 3 * n), bool); keep[:, n:2 * n] = True; x0 = n + n; keep[x0:x0 + aw] = True
        Fa = Film(nx, 3 * n, 1 / n, keep); g = patterns(nx, 3 * n, c, (k % 2) * 3).ravel()[Fa.keep]; pa = np.zeros(Fa.N); pb = np.zeros(Fa.N)
        pa[Fa.node(n, n)] = pb[Fa.node(n + L, n)] = 1; pa[Fa.node(n, 2 * n)] = pb[Fa.node(n + L, 2 * n)] = -1
        w = max(w, strip(Fa, tens(g), pa, pb) / ub(k0(c) * (L - aw) / n))
check("one pair of side arms, L = straight stretches only", w < 1, f"largest share {w:.3f}"); guard()

# width that changes along the strip: Lambda L is replaced by the integral of Lambda(w(x))
w = 0; n = 24
for c in (1., 4., 15.3):
    for k in range(8):
        L = 2 * n; nx = L + 2 * n; keep = np.zeros((nx, n), bool); wid = np.full(nx, n); wid[n:n + L] = np.clip(n + np.cumsum(rng.integers(-1, 2, L)), n // 2, n); off = (n - wid) // 2 * (k % 2)
        for i in range(nx): keep[i, off[i]:off[i] + wid[i]] = True
        Fa = Film(nx, n, 1 / n, keep); g = patterns(nx, n, c, (k % 2) * 3).ravel()[Fa.keep]; pa = np.zeros(Fa.N); pb = np.zeros(Fa.N)
        pa[Fa.node(n, off[n - 1])] = pb[Fa.node(n + L, off[n + L])] = 1; pa[Fa.node(n, off[n - 1] + n)] = pb[Fa.node(n + L, off[n + L] + n)] = -1
        w = max(w, strip(Fa, tens(g), pa, pb) / ub(sum(k0(c, q / n) for q in wid[n:n + L]) / n))
check("width changing between W/2 and W, Lambda L replaced by the integral", w < 1, f"largest share {w:.3f}")
# anisotropic patches: rate pi/(W sqrt c); stripes along the strip with local axes along and across reach it
m = 48; c = 4.; k = np.pi / c**.5; L = int(round(3 / k * m)); Fs = Film(L, m, 1 / m); S = tens(np.full(L * m, c)); S[:, 1, 1] = 1.; y = np.arange(m + 1) / m; p = np.cos(np.pi * y); p[0] /= 2; p[-1] /= 2
pa = np.zeros(Fs.N); pb = np.zeros(Fs.N); pa[Fs.node(np.zeros(m + 1, int), np.arange(m + 1))] = p; pb[Fs.node(np.full(m + 1, L), np.arange(m + 1))] = p; r = strip(Fs, S, pa, pb); kL = k * L / m
check("anisotropic film, 4 along and 1 across: rate pi/(W sqrt c)", r < ub(kL) and abs(r * np.cosh(kL) - 1) < .01, f"{r:.5f}, limit {ub(kL):.5f}"); must_fail("rate of isotropic patches used for anisotropic ones", r > ub(k0(4.) * L / m), f"{r:.4f} > {ub(k0(4.)*L/m):.4f}")
print("== LIMIT III: four wires, every local resistivity changed by a factor between A and B")
w = 0; n = 20; Fq = Film(n, n, 1 / n); z = lambda i, j: int(Fq.node(i, j))
for k in range(60):
    g = patterns(n, n, 5., k % 4); B = rng.uniform(1.2, 9); fac = patterns(n, n, B, (k // 4) % 4); f = np.zeros((Fq.N, 2)); cs = [z(0, 0), z(n, 0), z(n, n), z(0, n)]
    o = [(0, 1, 3, 2), (0, 2, 1, 3)][k % 2]; f[cs[o[0]], 0] = f[cs[o[2]], 1] = 1; f[cs[o[1]], 0] = f[cs[o[3]], 1] = -1; RR = []
    for S in (g, g / fac):
        A = Fq.mat(tens(S)); u = np.zeros((Fq.N, 2)); u[1:] = splu(A[1:, 1:].tocsc()).solve(f[1:]); RR.append(f.T @ u)
    R, Q = RR; w = max(w, abs(Q[0, 1] - (1 + B) / 2 * R[0, 1]) / ((B - 1) / 2 * np.sqrt(R[0, 0] * R[1, 1])))
check("60 films, factors 1 to B, parallel and crossed contacts", w < 1, f"largest share {w:.3f}")
print("geometry number g = sqrt(Ra Rb)/R4 of the even film and the unevenness (g+1)/(g-1) below which the reading keeps its sign:")
def tied(F, groups, a, b, S=None):
    A = F.mat(tens(np.ones(len(F.c))) if S is None else S).tolil(); n = F.N; P = np.arange(n)
    for gr in groups: P[gr] = gr[0]
    u, inv = np.unique(P, return_inverse=True); M = sp.csc_matrix((np.ones(n), (np.arange(n), inv)), (n, len(u))); A = (M.T @ A.tocsc() @ M).tocsc(); m = len(u); f = np.zeros((m, 2))
    for k, (p, q) in enumerate((a, b)): f[inv[groups[p][0]], k] = 1; f[inv[groups[q][0]], k] = -1
    x = np.zeros((m, 2)); x[1:] = splu(A[1:, 1:]).solve(f[1:]); return f.T @ x
n = 32
for d, wd in ((1, 4), (2, 4), (4, 4), (4, 1)):
    N = (d + 2) * n; f1 = Film(N, n, 1 / n); al = np.arange(n + 1); gr = [f1.node(np.zeros(n + 1, int), al), f1.node(np.full(n + 1, N), al)] + [f1.node(np.arange(x - wd // 2, x - wd // 2 + wd + 1), np.full(wd + 1, n)) for x in (n, n + d * n)]
    R = tied(f1, gr, (0, 1), (2, 3)); g = np.sqrt(R[0, 0] * R[1, 1]) / R[0, 1]; print(f"note  bar {d+2} W long, full end faces, side probes {d} W apart, {wd/32:.3f} W wide: g = {g:.3f}, needed {(g+1)/(g-1):.2f}"); guard()
for wd in (2, 6):
    f1 = Film(n, n, 1 / n); e = np.arange(wd + 1); gr = [f1.node(e, 0 * e), f1.node(n - e, 0 * e), f1.node(e, 0 * e + n), f1.node(n - e, 0 * e + n)]
    R = tied(f1, gr, (0, 1), (2, 3)); g = np.sqrt(R[0, 0] * R[1, 1]) / R[0, 1]; print(f"note  square, corner contacts {wd/32:.3f} of the side: g = {g:.3f}, needed {(g+1)/(g-1):.2f}")
print(f"peak {peak():.0f} MB, {time.time()-T0:.0f} s; {'ALL PASSED' if not BAD else 'FAILED: ' + '; '.join(BAD)}"); sys.exit(bool(BAD))
