"""Exact sums (no sampling) on any cluster: resonating state R and the resonating state with BOUND pairs of holes."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from state import *
def resonating(T, y, pairs=True):
    w = weights(T, y); S = rsums(T, w); Z = S(); B = T.bonds; r = {}
    pe = np.array([S({x: E0, z: E0}) / Z for x, z, k in B]); ab = np.array([w[x, k] * w[z, k] / w[x, 2] / w[z, 2] for x, z, k in B]); V = T.valid
    r["density"] = np.mean([S({x: E0}) / Z for x in range(T.N)]); F = ab * pe; r["F"] = F[V].mean(); r["Fmin"], r["Fmax"] = F[V].min(), F[V].max(); r["empty bonds"] = pe.sum(); r["sum a^2 P = <K>"] = (ab[V] ** 2 * pe[V]).sum()
    L = [S({x: np.eye(3)[k], z: np.eye(3)[k]}) / Z for x, z, k in B]; r["P paired"] = np.mean(L); r["Fup"] = F[[i for i in V if B[i][2] == 0]].mean(); r["Fdown"] = F[[i for i in V if B[i][2] == 1]].mean()
    if pairs:
        nb = {x: set() for x in range(T.N)}
        for x, z, k in B: nb[x].add(z); nb[z].add(x)
        D = []; far = []; kk = 0.
        for i in V:
            for j in V:
                if j < i and not set(B[i][:2]) & set(B[j][:2]):
                    q = S({x: E0 for x in B[i][:2] + B[j][:2]}) / Z; D.append(ab[i] * ab[j] * q); kk += 2 * (ab[i] * ab[j]) ** 2 * q
                    far.append(not any(a in nb[b] for a in B[i][:2] for b in B[j][:2]))
        un = sum(S({x: np.array([1., 0, 0])}) / Z for x in T.up[0]); assert abs(2 * r["sum a^2 P = <K>"] + un - T.N * (1 - r["density"])) < 1e-9      # particles = 2 pairs + unpaired
        D = np.array(D); far = np.array(far); r["<K(K-1)>"] = kk; r["pairs of disjoint bonds"] = len(D); r["<b+ b'> disjoint"] = D.mean(); r["far pairs"] = far.sum(); r["<b+ b'> far"] = D[far].mean(); r["far min"] = D[far].min()
    return r
def bound(T, dl):
    """sum over full coverings C of prod_{b in C}(sqrt(p) + sqrt(1-p) b+_b): states per site D-up, D-down, and for an empty site (e1, e2) = its dimer in bra and ket"""
    st = ["Du", "Dd", (0, 0), (0, 1), (1, 0), (1, 1)]
    def f(k):
        def c(i):
            q = [st[a] for a in i]; n = sum(a == ("Du", "Dd")[k] for a in q); e = [sum(isinstance(a, tuple) and a[l] == k for a in q) for l in (0, 1)]; return n + e[0] in (0, 2) and n + e[1] in (0, 2) and (n == 0 or n == 2) 
        return even(6, c)
    ONE = T.bonds[:3] + T.bonds[3 * T.M:3 * T.M + 3]      # one cell: this state is translation invariant
    up, dn = f(0), f(1); emp = np.array([0, 0, 1., 1, 1, 1])
    def mk(p): return Sums(T, np.tile(np.array([math.sqrt(1 - p)] * 2 + [math.sqrt(p)] * 4), (T.N, 1)), up, dn, up)
    a, b = 1e-6, .999
    for _ in range(20):
        p = (a + b) / 2; S = mk(p); Z = S(); h = S({0: emp}) / Z; a, b = (p, b) if h < dl else (a, p)
    x, z, k = T.bonds[0]; e2 = np.array([0, 0] + [1. * (q[1] == k) for q in st[2:]]); e1 = np.array([0, 0] + [1. * (q[0] == k) for q in st[2:]]); rt = math.sqrt((1 - p) / p); out = {"p": p, "density": h}
    out["F"] = np.mean([rt * S({x: np.array([0, 0] + [1. * (q[1] == k) for q in st[2:]]), z: np.array([0, 0] + [1. * (q[1] == k) for q in st[2:]])}) / Z for x, z, k in ONE])
    out["empty bonds"] = T.M * sum(S({x: emp, z: emp}) for x, z, k in ONE) / Z; D = []
    for x2, z2, k2 in (T.bonds if abs(dl - .1) < 1e-9 else []):
        if not {x2, z2} & {x, z}: f2 = np.array([0, 0] + [1. * (q[1] == k2) for q in st[2:]]); D.append(rt ** 2 * S({x: e1, z: e1, x2: f2, z2: f2}) / Z)
    out["<b+ b'> disjoint"] = np.mean(D) if D else math.nan; u = mk(1e-12); out["coverings (norm at p = 0)"] = u(); return out
if __name__ == "__main__":
    for key in (int(a) for a in sys.argv[1].split(",")):
        T = Kagome(key)
        for dl in (.05, .1, .15):
            y = find_y(T, dl); r = resonating(T, y, dl == .1); print(f"{key} doping {dl} y {y:.4f} A = sqrt2 F {math.sqrt(2)*r['F']:.4f} | " + ", ".join(f"{k} {v:.5g}" for k, v in r.items()))
            b = bound(T, dl); print(f"   bound resonating: A {math.sqrt(2)*b['F']:.4f} | " + ", ".join(f"{k} {v:.5g}" for k, v in b.items()) + f" | MB {peak():.0f}", flush=True)
