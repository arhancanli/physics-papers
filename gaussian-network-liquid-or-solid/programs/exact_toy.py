# Exact sums on toy networks (d = 2, unit of energy kT): two clamped and two hidden junctions, hidden ones on a 6 x 6 grid, all 64 graphs.
# T1 free energy computed from the Hamiltonian = relative entropy (Theorem 1.1(a)); T2 bound by pairs with known positions;
# T3 composition inequality in the form with the Renyi entropy (proof of Lemma 3.3); T4 second derivative at zero shear = variance of the score;
# T5 a network frozen in one law with ANOTHER repulsion afterwards can have negative energy; T6 frozen entanglement (a strand passing a pin).
# Checks of finite identities and inequalities, not a proof step.
import numpy as np, itertools, resource, sys
rng = np.random.default_rng(271); a2 = 0.10; g = 6
ax = (np.arange(g) + .5) / g; GRID = np.array([(x, y) for x in ax for y in ax]); n = len(GRID)
CL = np.array([(.05, .3), (.05, .8), (.95, .2), (.95, .7)]); I2 = np.eye(2); bad = 0
def rot(t): return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
def sq(F, D): return ((D @ F.T) ** 2).sum(-1)
def law(F, p0, kind, vfac=1.0):
    """array over (clamp choice, graph): kind 'prob' = probability of the record, 'ham' = partition function Z of H with repulsion vfac*v"""
    def w(D):
        r = sq(F, D) / (2 * a2); p = p0 * np.exp(-r)
        return (1 - p, p) if kind == 'prob' else (np.exp(vfac * np.log1p(-p)), np.exp(-r))
    HH = w(GRID[:, None, :] - GRID[None, :, :]); CH = [w(GRID - c) for c in CL]; out = []
    for i, j in itertools.product(range(4), repeat=2):
        cc = w(CL[i] - CL[j])
        for e in itertools.product((0, 1), repeat=6):
            out.append(cc[e[0]] * ((CH[i][e[1]] * CH[j][e[2]]) @ HH[e[5]] @ (CH[i][e[3]] * CH[j][e[4]])) / n ** 2 / 16)
    return np.array(out)
def pairbound(F, p0):
    def kl(D):
        p = p0 * np.exp(-sq(I2, D) / (2 * a2)); q = p0 * np.exp(-sq(F, D) / (2 * a2))
        return p * np.log(p / q) + (1 - p) * np.log((1 - p) / (1 - q))
    return kl(GRID[:, None, :] - GRID[None, :, :]).mean() + 4 * np.mean([kl(GRID - c).mean() for c in CL]) + np.mean([kl(c - e) for c in CL for e in CL])
def D(P, Q): return float((P * np.log(P / Q)).sum())
gap = 9.; lowest = 9.
for t in range(10):
    p0 = rng.uniform(.3, .95); s, s2 = rng.uniform(1.1, 2., 2); O = rot(rng.uniform(0, np.pi)); O2 = rot(rng.uniform(0, np.pi))
    F = O @ np.diag([s, 1 / s]) @ O.T; H = O2 @ np.diag([s2, 1 / s2]) @ O2.T
    P1, PF, PH = law(I2, p0, 'prob'), law(F, p0, 'prob'), law(H @ F, p0, 'prob')
    Z1, ZF = law(I2, p0, 'ham'), law(F, p0, 'ham'); free = float((P1 * np.log(Z1 / ZF)).sum()); d = D(P1, PF); b = pairbound(F, p0)
    bad += abs(P1.sum() - 1) > 1e-12; bad += abs(PF.sum() - 1) > 1e-12; bad += abs(free - d) > 1e-11; bad += not 0 <= d <= b
    for tt in (.05, .2, .5, 1.):
        ren = np.log((PF ** (1 + tt) * PH ** (-tt)).sum()) / tt; gp = (1 + 1 / tt) * d + ren - D(P1, PH); gap = min(gap, gp); bad += gp < -1e-12
    h = 1e-3; Pp, Pm = law(np.diag([np.exp(h), np.exp(-h)]), p0, 'prob'), law(np.diag([np.exp(-h), np.exp(h)]), p0, 'prob')
    fisher = float((P1 * ((Pp - Pm) / (2 * h) / P1) ** 2).sum()); second = (D(P1, Pp) + D(P1, Pm)) / h ** 2; bad += abs(second / fisher - 1) > 1e-4
    vf = rng.uniform(2, 8); Y1, YF = law(I2, .95, 'ham', vf), law(np.diag([1 / s, s]), .95, 'ham', vf); W = law(I2, .3, 'prob'); lowest = min(lowest, float((W * np.log(Y1 / YF)).sum()))
    if t < 4: print(f"T1-T4 p0={p0:.2f} s={s:.2f}: free energy {free:.6f} = relative entropy {d:.6f} <= pair bound {b:.6f}; second derivative {second:.5f}, Fisher information {fisher:.5f}")
print(f"T3 smallest gap in the composition inequality {gap:.2e}; T5 lowest energy with another repulsion {lowest:.4f}")
# T6: strand A - m1 - h - m2 - B past a pin; class = winding number of the path about the pin
g3 = 9; bx = (np.arange(g3) + .5) / g3 * 1.4 - .2; M = np.array([(x, y) for x in bx for y in bx]); nm = len(M)
A, B, PIN, p0, b2 = np.array([0., .45]), np.array([1., .5]), np.array([.52, .47]), .9, .12
def ang(P, Q): u, v = P - PIN, Q - PIN; return np.arctan2(u[..., 0] * v[..., 1] - u[..., 1] * v[..., 0], (u * v).sum(-1))
aA, aB, aM, ref = ang(A[None], M), ang(M, B[None]), ang(M[:, None, :], M[None, :, :]), ang(A, B)
def record(F):
    half = np.exp(-sq(F, M[:, None, :] - M[None, :, :]) / b2); b1 = np.exp(-sq(F, M - A) / b2)[:, None] * half; b3 = np.exp(-sq(F, M - B) / b2)[:, None] * half
    pa, pb = p0 * np.exp(-sq(F, M - A) / (2 * b2)), p0 * np.exp(-sq(F, M - B) / (2 * b2)); b1 /= b1.sum(0); b3 /= b3.sum(0)
    out = {'none': ((1 - pa) * (1 - pb)).mean(), 'A': (pa * (1 - pb)).mean(), 'B': ((1 - pa) * pb).mean()}
    for h in range(nm):
        tot = (aA + aM[:, h])[:, None] + (aB - aM[:, h])[None, :]; k = np.rint((tot - ref) / (2 * np.pi)).astype(int); w = np.outer(b1[:, h], b3[:, h]) * pa[h] * pb[h] / nm
        for kk in np.unique(k): out[int(kk)] = out.get(int(kk), 0.) + w[k == kk].sum()
    return out
R1 = record(I2); ks = [k for k in R1 if isinstance(k, int)]; single = 9.
for t in range(6):
    s = rng.uniform(1.2, 2.5); O = rot(rng.uniform(0, np.pi)); RF = record(O @ np.diag([s, 1 / s]) @ O.T); g1, gF = sum(R1[k] for k in ks), sum(RF[k] for k in ks)
    dg = sum(R1[k] * np.log(R1[k] / RF[k]) for k in ('none', 'A', 'B')) + g1 * np.log(g1 / gF); dc = sum(R1[k] * np.log(R1[k] / RF[k]) for k in R1)
    bad += abs(sum(R1.values()) - 1) > 1e-9; bad += abs(sum(RF.values()) - 1) > 1e-9; bad += dc < dg; single = min([single] + [np.log(R1[k] / RF[k]) - np.log(g1 / gF) for k in ks])
    print(f"T6 s={s:.2f}: energy with frozen graph {dg:.5f}, with frozen graph and class {dc:.5f}")
print(f"T6 a single class can lower the energy: {single:.3f}")
print(("RESULT ok" if bad == 0 else f"RESULT FAIL {bad}") + f"; memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2 ** 20 if sys.platform == 'darwin' else 1024):.0f} MB")
