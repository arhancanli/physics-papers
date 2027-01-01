"""evaluate.py FILE [DOPING]: evaluation of readings of the 24-site experiment. One line per shot:
   SETTING ROLE PHASE BITS      SETTING L, Z, Q or T; ROLE 0, 1, 2 (sublattice read without the further CNOT; - for L, Z, T); PHASE in units of 45 degrees (0..3); BITS = 96 characters n d s h
Settings: L: n, d, s along Z, h along X.  Z: n, s along Z, d, h along X.  Q: CNOT n -> s on the two other sublattices, phase exp(i PHASE pi/4) on n = 1, then n, d, h along X, s along Z.  T: no further CNOT, n, d, h along X, s along Z.  X results: 0 for +, 1 for -."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from near import *
def main(path, dl):
    L = Lab(24, dl, np.random.default_rng(0)); N = 24; T = L.T; D = {}
    for l in open(path):
        if l[0] == "#" or not l.strip(): continue
        a, r, p, b = l.split(); D.setdefault((a, r), []).append((int(p) if p != "-" else 0, [int(c) for c in b]))
    M = {}; G = []
    def add(k, v): M.setdefault(k, []).append(np.asarray(v, float))
    for (a, r), v in D.items():
        ph = np.array([p for p, _ in v]); n, d, s, h = (np.array([b for _, b in v]).T[q * N:q * N + N] for q in range(4))
        if a == "L":
            u = n ^ d; add("label checks", np.mean([(u if k == 0 else d)[list(t)].sum(0) % 2 == 0 for k, t in T.tri[1:]], 0)); w = []
            for k, t in T.tri[1:]:
                for q in range(3): x, z = t[q], t[(q + 1) % 3]; m = ((u if k == 0 else d)[[x, z]].sum(0) == 2) & (n[x] + n[z] == 2); w.append((m, s[x] != s[z]))
            add("pairs with opposite spins", np.concatenate([b[m] for m, b in w]))
        elif a == "Z":
            t = (1 - 2 * d) * (-1) ** (h * s); e = L.evalZ(n, s, t); add("holes / sites", e["holes"] / N); add("empty bonds", e["empty"]); add("far spin sum", e["far"]); add("six labels (weighted)", e["six"]); lp = loops(T); g = gweights(T, L.w, n.astype(np.uint8), s.astype(np.uint8), lp); add("pairs of hexagons (weighted)", sum(g[i] * t[list(q)].prod(0) for i, q in enumerate(lp)))
        elif a == "T": add("T (single holes)", evalT(T, 1 - 2 * n, s, (1 - 2 * d) * (-1) ** (h * s)))
        else:
            r = int(r); f = np.array([(s[x] if x % 3 == r else 1 - s[x]) for x in range(N)]); e = L.evalQ(r, 1 - 2 * n, s, (1 - 2 * d) * (-1) ** (h * f)); c = np.cos(ph * math.pi / 2); m = abs(c) > .5
            for k, q in (("A", "A"), ("up", "A, up bonds"), ("down", "A, down bonds")): add(q, np.rint(c[m]) * e[k][m])
            G.append((ph, e["G"]))
    if G and len({int(p) for ph, _ in G for p in ph}) == 4: M["G (four phases)"] = [g for _, g in G]      # with fewer phases terms that change the number by 4 remain
    for k, v in M.items(): v = np.concatenate(v); print(f"{k:28s} {v.mean():9.4f} +- {v.std()/len(v)**.5:.4f}   ({len(v)} values)")
def sample(path, n, dl, seed):
    """readings of the noise-free resonating state, written in the format above"""
    rng = np.random.default_rng(seed); L = Near(rng); N = 24; f = open(path, "w"); f.write("# simulated, no noise\n")
    def out(a, r, p, n_, d_, s_, h_):
        for j in range(n_.shape[1]): f.write(f"{a} {r} {p[j]} " + "".join(str(int(v)) for v in np.r_[n_[:, j], d_[:, j], s_[:, j], h_[:, j]]) + "\n")
    no, sp, d = L.config(n); h = rng.integers(0, 2, (N, n)); out("L", "-", ["-"] * n, no, d, sp, h)
    no, sp, t = L.R_Z(n); no = no.astype(int); sp = sp.astype(int); h = rng.integers(0, 2, (N, n)); out("Z", "-", ["-"] * n, no, (t * (-1) ** (h * sp) < 0) * 1, sp, h)
    for r in range(3):
        m = n // 3; p = rng.integers(0, 2, m) * 2; q, s2, t = L.R_Q(m, r, p * math.pi / 4); s2 = s2.astype(int); h = rng.integers(0, 2, (N, m)); fl = np.array([(s2[x] if x % 3 == r else 1 - s2[x]) for x in range(N)]); out("Q", r, p, (q < 0) * 1, (t * (-1) ** (h * fl) < 0) * 1, s2, h)
    q, s2, t = L.readT("R", n); h = rng.integers(0, 2, (N, n)); out("T", "-", ["-"] * n, (q < 0) * 1, (t * (-1) ** (h * s2) < 0) * 1, s2, h)
if __name__ == "__main__":
    if sys.argv[1] == "sample": sample(sys.argv[2], int(sys.argv[3]), .1, int(sys.argv[4]))
    else: main(sys.argv[1], float(sys.argv[2]) if len(sys.argv) > 2 else .1)
