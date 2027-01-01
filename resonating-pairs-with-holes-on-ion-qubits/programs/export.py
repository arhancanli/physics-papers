"""export.py OUTDIR : the circuits as OpenQASM 2 files (12 and 24 sites, doping 0.1), then a test: the 12-site FILE is read back by a small simulator with complex amplitudes and compared with the formula.
Qubits q[x] occupation, q[N+x] label d, q[2N+x] spin, q[3N+x] helper. Readings are added for the setting wanted (see the paper)."""
import os, sys, re; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from state import *
def write(T, y, path):
    o = ['OPENQASM 2.0;', 'include "qelib1.inc";', f'// {T.N} kagome sites, y = {y:.12f}; rzz(t) = exp(-i t Z Z / 2)', f'// up triangles {T.up}', f'// down triangles {T.dn}', f'// open root triangle {T.up[0]}', f'qreg q[{4*T.N}];']
    for g in flat(circuit(T, y)):
        if g[0] == "ry": o.append(f"ry({g[2]:.12f}) q[{g[1]}];")
        elif g[0] == "zy": o += [f"rx(pi/2) q[{g[2]}];", f"rzz({g[3]:.12f}) q[{g[1]}],q[{g[2]}];", f"rx(-pi/2) q[{g[2]}];"]
        else: o.append(f"{g[0]} q[{g[1]}],q[{g[2]}];")
    open(path, "w").write("\n".join(o) + "\n")
def read(path):
    k = np.zeros(1, U); a = np.ones(1, complex); two = 0
    def mix(t, m):
        nonlocal k, a
        b = ((k >> U(t)) & U(1)).astype(int); K = np.r_[k & ~U(1 << t), k | U(1 << t)]; A = np.r_[a * m[0][b], a * m[1][b]]; o = np.argsort(K, kind="stable"); K = K[o]; A = A[o]; i = np.flatnonzero(np.r_[True, K[1:] != K[:-1]]); A = np.add.reduceat(A, i); K = K[i]; s = abs(A) > 1e-12; k, a = K[s], A[s]
    for l in open(path):
        m = re.match(r"(rx|ry|rzz|cx|cz)(?:\(([^)]*)\))? q\[(\d+)\](?:,q\[(\d+)\])?;", l)
        if not m: continue
        n, th, p, q = m.groups(); p = int(p); th = {None: 0., "pi/2": math.pi / 2, "-pi/2": -math.pi / 2}.get(th) if th in (None, "pi/2", "-pi/2") else float(th); c, s = math.cos(th / 2), math.sin(th / 2)
        if n == "ry": mix(p, np.array([[c, -s], [s, c]]))
        elif n == "rx": mix(p, np.array([[c, -1j * s], [-1j * s, c]]))
        else:
            q = int(q); two += 1; bp = (k >> U(p)) & U(1); bq = (k >> U(q)) & U(1)
            if n == "rzz": a = a * np.exp(-.5j * th * (1 - 2. * bp) * (1 - 2. * bq))
            elif n == "cz": a = a * (1 - 2. * (bp & bq))
            else: k = k ^ (bp << U(q)); o = np.argsort(k); k = k[o]; a = a[o]
    return k, a, two
if __name__ == "__main__":
    out = sys.argv[1]
    for key in (12, 24):
        T = Kagome(key); y = find_y(T, .1); write(T, y, f"{out}/circuit{key}.qasm")
        if key == 12:
            k, a, two2 = read(f"{out}/circuit12.qasm"); b = [np.array([(k >> U(q * 12 + x)) & U(1) for x in range(12)]).astype(int) for q in range(4)]; A = amp(T, weights(T, y), b[0], b[2], b[1])
            print(f"circuit12.qasm read back: two-qubit gates {two2}, terms {len(k)}, |overlap with the formula| {abs((A * a).sum()) / math.sqrt((A**2).sum() * (abs(a)**2).sum()):.10f}; MB {peak():.0f}")
        d, per = depth(circuit(T, y)); print(f"{key} sites: two-qubit gates {two(circuit(T, y))}, layers {d}, gates per layer", [per[l] for l in sorted(per)])
