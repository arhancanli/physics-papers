#!/usr/bin/env python3
"""Free energies of small open slabs of hard-core pairs. Floating point; not used in the proofs.
Model: H(A) = - sum_b (e^{iA_b} S_x^* S_y + h.c.), full Fock space, temperature T, t = 1.
Strip {1..n} x Z/L, open in direction 1, periodic in direction 2 (one plane of the slab).
Every line ends with ok or BAD; a control is ok when the false statement fails."""
import numpy as np, sys, time, resource
rng = np.random.default_rng(20270102)
bad = 0
def line(name, good, text):
    global bad
    bad += (not good)
    print(f"{'ok ' if good else 'BAD'} {name}: {text}", flush=True)
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r / (1048576 if sys.platform == "darwin" else 1024)

class Graph:
    """N sites, bonds (x,y): a particle that goes from y to x gets e^{iA}."""
    def __init__(self, N, bonds, hop=None):
        self.N, self.bonds = N, bonds
        self.hop = np.ones(len(bonds)) if hop is None else np.asarray(hop, float)
        self.sec = []
        for k in range(N // 2 + 1):                       # sector N-k has the spectrum of sector k
            st = [s for s in range(1 << N) if bin(s).count("1") == k]
            ix = {s: i for i, s in enumerate(st)}
            I, J, B = [], [], []
            for b, (x, y) in enumerate(bonds):
                for s in st:
                    if (s >> y) & 1 and not (s >> x) & 1:
                        I.append(ix[s ^ (1 << y) ^ (1 << x)]); J.append(ix[s]); B.append(b)
            self.sec.append((len(st), np.array(I, int), np.array(J, int), np.array(B, int), 1 if 2 * k == N else 2))
    def F(self, A, T, grad=False):
        """free energy, and dF/dA"""
        ev, gr = [], []
        for d, I, J, B, mult in self.sec:
            H = np.zeros((d, d), complex)
            amp = -self.hop[B] * np.exp(1j * np.asarray(A)[B]) if len(B) else np.zeros(0)
            np.add.at(H, (I, J), amp); H = H + H.conj().T
            if grad:
                e, V = np.linalg.eigh(H); del H; gr.append((e, V, I, J, B, amp, mult))
            else:
                e = np.linalg.eigvalsh(H)
            ev.append((e, mult))
        e0 = min(e[0] for e, _ in ev)
        Z = sum(m * np.exp(-(e - e0) / T).sum() for e, m in ev)
        f = e0 - T * np.log(Z)
        if not grad: return f
        g = np.zeros(len(self.bonds))
        for e, V, I, J, B, amp, mult in gr:
            if len(B) == 0: continue
            p = mult * np.exp(-(e - e0) / T) / Z
            rho = (V * p) @ V.conj().T
            np.add.at(g, B, 2 * np.real(1j * amp * rho[J, I]))
        return f, g

def strip(n, L, cut_layer=None):
    idx = lambda i, x: (i - 1) * L + x % L
    bonds, hop = [], []
    for i in range(1, n + 1):
        for x in range(L):
            bonds.append((idx(i, x + 1), idx(i, x))); hop.append(0 if i == cut_layer else 1)           # direction 2
            if i < n: bonds.append((idx(i + 1, x), idx(i, x))); hop.append(0 if cut_layer in (i, i + 1) else 1)  # direction 1
    return bonds, hop, idx

print("1. Phases cost free energy, D(A) >= 0, on a strip 3 x 4 and on a triangle with a tail")
T = 0.2
bonds, hop, idx = strip(3, 4)
G = Graph(12, bonds)
F0 = G.F(np.zeros(len(bonds)), T)
d = [G.F(rng.uniform(-np.pi, np.pi, len(bonds)), T) - F0 for _ in range(6)]
line("D(A) >= 0", min(d) > 0, f"smallest of 6 random fields {min(d):.3f}")
tri = Graph(4, [(1, 0), (2, 1), (0, 2), (3, 2)])
pi = np.array([np.pi, 0, 0, 0]); r = min(tri.F(rng.uniform(-np.pi, np.pi, 4), T) - tri.F(pi, T) for _ in range(40))
line("control: reference state with flux pi in the triangle", r < 0, f"smallest difference {r:.3f}, must be negative")

print("2. Cutting a cube out of the slab and closing it: strip 3 x 4 -> torus 3 x 3 and a rest of 3 sites")
def close(A):
    """phases of Lemma 3 for the open 3 x 3 square in columns 0,1,2"""
    AA = dict(zip(bonds, A)); m = 3
    a2 = lambda i, x: AA[(idx(i, x + 1), idx(i, x))]
    a1 = lambda i, x: AA[(idx(i + 1, x), idx(i, x))]
    b = {(i, x): a1(i, x) + a2(i + 1, x) - a1(i, x + 1) - a2(i, x) for i in (1, 2) for x in (0, 1)}
    phi = sum(b.values()); k = round(phi / (2 * np.pi)); th = (2 * np.pi * k - phi) / (2 * m - 1)
    u = {1: 0.0}                                          # closing bond of row i, from column 2 to column 0
    for i in (1, 2): u[i + 1] = u[i] + th - a1(i, 2) + a1(i, 0)
    v = {0: 0.0}                                          # closing bond of column x, from layer 3 to layer 1
    for x in (0, 1): v[x + 1] = v[x] - th + a2(1, x) - a2(3, x)
    corner = v[2] + u[1] - v[0] - u[3]
    return u, v, phi, k, th, corner
B2 = bonds + [(idx(i, 0), idx(i, 2)) for i in (1, 2, 3)] + [(idx(1, x), idx(3, x)) for x in range(3)]
keep = [1 if (b[0] % 4 < 3) == (b[1] % 4 < 3) else 0 for b in bonds]
Gc = Graph(12, B2, keep + [1] * 6)
changed = keep.count(0) + 6
Fc0 = Gc.F(np.zeros(len(B2)), T); worst = 0; low = 9; face = 0
for _ in range(6):
    A = rng.uniform(-np.pi, np.pi, len(bonds)); u, v, phi, k, th, corner = close(A)
    face = max(face, abs(np.angle(np.exp(1j * (corner - th)))))
    Ac = np.concatenate([A, [u[1], u[2], u[3]], [v[0], v[1], v[2]]])
    f, fc = G.F(A, T), Gc.F(Ac, T)
    worst = max(worst, abs(f - fc)); low = min(low, (f - F0) - (fc - Fc0))
line("the closing faces all have the flux theta/(2m-1)", face < 1e-9, f"largest error {face:.1e} (corner face, 6 fields)")
line("|F_slab - F_cut| <= number of changed bonds", max(worst, abs(F0 - Fc0)) <= changed, f"largest {max(worst, abs(F0-Fc0)):.3f}, bound {changed}")
line("control: D_slab >= D_cut without an error term", low < 0, f"smallest difference {low:.3f}, must be negative")

print("3. Fields of lowest total free energy: D(A) + (1/2g^2) sum b'^2 - (H/g^2) flux, all phases free")
def minimum(n, L, T, g2, H, cut_layer=None, hopping=True, starts=3):
    bonds, hop, idx = strip(n, L, cut_layer)
    if not hopping: hop = [0] * len(bonds)
    Gr = Graph(n * L, bonds, hop); nb = len(bonds)
    C = np.zeros(((n - 1) * L, nb)); pos = {b: j for j, b in enumerate(bonds)}
    for i in range(1, n):
        for x in range(L):
            r = (i - 1) * L + x
            C[r, pos[(idx(i + 1, x), idx(i, x))]] += 1; C[r, pos[(idx(i + 1, x + 1), idx(i + 1, x))]] += 1
            C[r, pos[(idx(i + 1, x + 1), idx(i, x + 1))]] -= 1; C[r, pos[(idx(i, x + 1), idx(i, x))]] -= 1
    F0 = Gr.F(np.zeros(nb), T)
    from scipy.optimize import minimize
    def en(A):
        f, g = Gr.F(A, T, grad=True); b = C @ A          # the field outside the strip costs nothing here: b' = 0 there
        return f - F0 + (b @ b) / (2 * g2) - H * b.sum() / g2, g + C.T @ b / g2 - H * C.sum(0) / g2
    best = None
    for s in range(starts):
        r = minimize(en, rng.normal(0, 0.05 + 0.5 * s, nb), jac=True, method="BFGS", options=dict(gtol=1e-7, maxiter=300))
        if best is None or r.fun < best[0]: best = (r.fun, r.x)
    A = best[1]; b = C @ A
    return dict(E=best[0], flux=b.sum() / L, D=Gr.F(A, T) - F0, B=(b @ b) / L, prof=[b[(i - 1) * L:i * L].mean() / H for i in range(1, n)])
def ln(n, s):
    q = 1 + s / 2 - np.sqrt(s + s * s / 4); return (q - q ** n) / ((1 - q) * (1 + q ** n))
for (n, L, g2, H) in [(3, 3, 1.0, 0.1), (4, 3, 1.0, 0.1), (3, 3, 4.0, 0.3)]:
    r = minimum(n, L, 0.2, g2, H, starts=1 if n == 4 else 3)
    ok = ln(n, g2) * H - 1e-6 <= r["flux"] <= 2 * (n - 1) * H and r["D"] * g2 / L + r["B"] / 2 <= H * r["flux"] + 1e-6
    line(f"n = {n}, L = {L}, g^2 = {g2}, H = {H}, T = 0.2", ok,
         f"flux/(H x face) = {r['flux']/H:.3f}, lower bound l_n = {ln(n,g2):.3f}, without electrons {n-1}; field between layers / H: " + " ".join(f"{p:.3f}" for p in r["prof"]))
r = minimum(3, 3, 0.2, 1.0, 0.1, hopping=False, starts=1)
line("control: no hopping", abs(r["flux"] / 0.1 - 2) < 1e-4, f"flux/(H x face) = {r['flux']/0.1:.3f} = n - 1: nothing is expelled")
r1, r2 = minimum(3, 3, 0.2, 1.0, 0.1)["flux"], minimum(3, 3, 20.0, 1.0, 0.1)["flux"]
line("control: temperature 20", r2 / 0.1 > 1.95 and r1 < r2, f"flux/(H x face) = {r2/0.1:.3f} against {r1/0.1:.3f} at T = 0.2")
r = minimum(4, 3, 0.2, 1.0, 0.1, cut_layer=2, starts=1)
line("layer 2 of 4 without hopping carries no current", abs(r["prof"][0] - r["prof"][1]) < 1e-4, "field between layers / H: " + " ".join(f"{p:.3f}" for p in r["prof"]) + " (equal on both sides of that layer)")
print(f"peak memory {peak():.0f} MB; {bad} bad"); sys.exit(1 if bad else 0)
