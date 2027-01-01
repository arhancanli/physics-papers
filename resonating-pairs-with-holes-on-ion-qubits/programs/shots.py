"""shots.py CLUSTER DOPING SHOTS SEED: readings as the machine would give them (no noise), for the resonating state R and for states that imitate it, and ONE evaluation for all.
R: drawn from the full superposition (up to 10^5 packings per shot). Imitations: see the function names."""
import os, sys, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from paths import *
def xread(K, A, nb, rng):
    """sequential readings of nb qubits along X on a superposition with sorted keys; result +1, -1 for each"""
    out = np.zeros(nb)
    for q in range(nb - 1, -1, -1):
        h = np.searchsorted(K, U(1 << q)); K1 = K[h:] ^ U(1 << q); A1 = A[h:]; K0 = K[:h]; A0 = A[:h]; k = np.concatenate([K0, K1]); o = np.argsort(k, kind="stable"); k = k[o]; f = np.r_[True, k[1:] != k[:-1]]; i = np.flatnonzero(f); P = []
        for r in (1, -1): a = np.add.reduceat(np.concatenate([A0, r * A1])[o], i); P.append((float((abs(a) ** 2).sum()), a))
        c = int(rng.random() * (P[0][0] + P[1][0]) >= P[0][0]); out[q] = 1 - 2 * c; K = k[i]; A = P[c][1]; m = abs(A) ** 2 > 1e-26 * P[c][0]; K = K[m]; A = A[m]
    return out
class Lab:
    def __init__(s, key, dl, rng):
        s.T = T = Kagome(key); s.N = T.N; s.y = find_y(T, dl); s.w = weights(T, s.y); s.rng = rng; s.dl = dl; s.P = Paths(T, s.y); K, A = patterns(T, np.ones((T.N, 3)), np.zeros(T.N, int), np.ones(T.N), np.zeros(T.N)) if False else (None, None)
        s.nb = {x: [z for a, b, k in T.bonds for z in ((b,) if a == x else (a,) if b == x else ())] for x in range(s.N)}
    def config(s, n):
        s.P.noise(n, s.rng); B = s.P.draw(s.rng); return B[:s.N], B[2 * s.N:3 * s.N], B[s.N:2 * s.N]
    # ------- evaluation (the same for every state)
    def evalQ(s, role, q, sp, t):
        """q = n readings (+1, -1), sp = spin readings (0, 1), t = corrected label readings; arrays (N, shots)"""
        q = q * (sp == 0); V = []; kd = []; E = []
        for i in s.T.valid:
            x, z, k = s.T.bonds[i]
            if (x % 3 == role) != (z % 3 == role): V.append((1. if x % 3 == role else -1.) * q[x] * q[z] * (t[x] * t[z] if k else 1.)); kd.append(k); E.append((x, z))
        V = np.array(V); kd = np.array(kd); a, b = np.array([(a, b) for a in range(len(E)) for b in range(a) if not set(E[a]) & set(E[b])]).T
        return dict(A=V.mean(0), up=V[kd == 0].mean(0), down=V[kd == 1].mean(0), G=(V[a] * V[b]).mean(0))
    def evalZ(s, n, sp, t):
        T = s.T; n = n.astype(int); sz = n * (.5 - sp); g = gweights(T, s.w, n.astype(np.uint8), sp.astype(np.uint8)); W = np.array([t[list(h)].prod(0) for h in T.hexa])
        return dict(empty=sum((n[x] + n[z] == 0) * 1. for x, z, k in T.bonds), far=sum((sz[a::3].sum(0) ** 2 - (sz[a::3] ** 2).sum(0)) / 2 for a in range(3)), six=(W * g).sum(0), g2=(g ** 2).sum(0), holes=(1 - n).sum(0) * 1.)
    def signs(s, sh): return s.rng.choice([-1., 1.], sh)
    # ------- the resonating state; part = 'all', 'd fixed' (labels thrown away or dephased), 'mixture' (no coherence at all)
    def R_Q(s, n, role, ph, part="all"):
        N = s.N; no, sp, d = s.config(n); r2 = np.array([x % 3 != role for x in range(N)]); s2 = np.where(r2[:, None], sp ^ no, sp); q = s.signs((N, n)); t = s.signs((N, n))
        if part == "mixture": return q, s2, t
        for j in range(n):
            sig = np.where(r2, 1 - s2[:, j], s2[:, j]); must = s2[:, j] == 1; K, A = patterns(s.T, s.w, sig, np.ones(N, bool), must)
            if part == "d fixed": m = (K >> U(N)) == U(int(sum(int(b) << x for x, b in enumerate(d[:, j])))); K = K[m]; A = A[m]
            c = np.zeros(len(K)); 
            for x in range(N): c += ((K >> U(x)) & U(1)).astype(float)
            r = xread(K, A * np.exp(1j * ph[j] * c), 2 * N, s.rng); q[:, j] = r[:N]; 
            if part == "all": t[:, j] = r[N:]
        return q, s2, t
    def R_Z(s, n):
        N = s.N; no, sp, d = s.config(n); t = np.zeros((N, n))
        for j in range(n): K, A = patterns(s.T, s.w, sp[:, j], no[:, j], no[:, j]); t[:, j] = xread(K >> U(N), A, N, s.rng) if len(K) == 1 or np.all(np.diff((K >> U(N)).astype(np.int64)) > 0) else xread(*(lambda o: ((K >> U(N))[o], A[o]))(np.argsort(K >> U(N))), N, s.rng)
        return no, sp, t
    # ------- pairs on ONE covering, each present or absent coherently with weight p; free = incoherent single holes that have no empty neighbour
    def cover(s, n, free):
        """for each shot: list of dimers (x, z) oriented, list of free holes"""
        T = s.T; out = []
        if free == 0:
            if not hasattr(s, "K0"): w = np.ones((s.N, 3)); s.K0 = s.fullcov()
            return [(s.K0[i], []) for i in s.rng.integers(len(s.K0), size=n)]
        L2 = s.free_lab[free]
        while len(out) < n:
            no, sp, d = L2.config(400); u = no ^ d; rt = list(T.up[0])
            for j in range(400):
                if u[rt, j].sum() % 2: continue       # closed covering: a singlet or nothing in the root triangle
                dm = []
                for k, t in T.tri:
                    o = [a for a in range(3) if (d if k else u)[t[a], j]]
                    if len(o) == 2: dm.append((t[o[0]], t[o[1]]) if o[1] - o[0] == 1 else (t[2], t[0]))
                e = np.flatnonzero(no[:, j] == 0)
                if not any(b in s.nb[a] for a in e for b in e): out.append((dm, list(e)))
                if len(out) == n: break
        return out
    def fullcov(s):
        res = []; T = s.T
        def go(x, used, dm):
            while x < s.N and used >> x & 1: x += 1
            if x == s.N: res.append(dm); return
            for a, b, k in T.bonds:
                if x in (a, b) and not (used >> a & 1 or used >> b & 1): go(x, used | 1 << a | 1 << b, dm + [(a, b)])
        go(0, 0, []); return res
    def P_Q(s, n, role, ph, p, free=0):
        N = s.N; q = s.signs((N, n)); sp = np.zeros((N, n), int); rng = s.rng
        for j, (dm, e) in enumerate(s.cover(n, free)):
            for x, z in dm:
                if (x % 3 == role) == (z % 3 == role):
                    r = rng.random()
                    if r > p: sp[x if r < (1 + p) / 2 else z, j] = 1
                elif rng.random() < (1 + p) / 2:
                    sg = 1 if x % 3 == role else -1; a, b = math.sqrt(p), math.sqrt((1 - p) / 2); pr = abs(a + sg * b * np.exp(2j * ph[j])) ** 2 / 2 / (a * a + b * b); same = rng.random() < pr; q[z, j] = q[x, j] if same else -q[x, j]
                else: sp[x, j] = sp[z, j] = 1
        return q, sp, np.ones((N, n))
    def P_Z(s, n, p, free=0):
        no = np.zeros((s.N, n), int); sp = no.copy()
        for j, (dm, e) in enumerate(s.cover(n, free)):
            for x, z in dm:
                if s.rng.random() > p: no[x, j] = no[z, j] = 1; sp[(x, z)[s.rng.integers(2)], j] = 1
        return no, sp, s.signs((s.N, n))
    # ------- product state: holes condensed on 120 degree order, phases such that every bond has a positive pair amplitude, common random rotation of the spins
    def M(s, n):
        a = s.rng.normal(size=(4, n)); a /= np.sqrt((a ** 2).sum(0)); al, be = a[0] + 1j * a[1], a[2] + 1j * a[3]; X = np.zeros((2, s.N, n), complex)
        for q in range(3):
            th = 2 * math.pi * q / 3; c, d = np.exp(1j * math.pi * (.5, -.5, .5)[q]) * math.cos(th / 2), np.exp(1j * math.pi * (.5, -.5, .5)[q]) * math.sin(th / 2); X[0, q::3] = al * c - be.conj() * d; X[1, q::3] = be * c + al.conj() * d
        return X * math.sqrt(1 - s.dl)
    def M_Q(s, n, role, ph):
        X = s.M(n); r1 = np.array([x % 3 == role for x in range(s.N)])[:, None]; v = np.where(r1, X[0], X[1]); nn = s.dl + abs(v) ** 2; sp = (s.rng.random(nn.shape) >= nn) * 1; q = np.where(s.rng.random(nn.shape) < abs(math.sqrt(s.dl) + v * np.exp(1j * ph)) ** 2 / 2 / nn, 1., -1.); return q, sp, np.ones(q.shape)
    def M_Z(s, n):
        X = s.M(n); r = s.rng.random(X[0].shape); no = (r >= s.dl) * 1; sp = (r >= s.dl + abs(X[0]) ** 2) * 1; return no, sp, np.ones(r.shape)
PH = np.array([0, .25, .5, .75]) * math.pi
def run(key, dl, n, seed, nR):
    rng = np.random.default_rng(seed); L = Lab(key, dl, rng); t0 = time.time(); res = {}; N = L.N
    def Q(f, n, fixed):       # fixed: phase 0 in every shot (pair signal); else the four phases at random (number-conserving signal)
        o = []
        for role in range(3):
            m = n // 3; ph = np.zeros(m) if fixed else rng.choice(PH, m); o.append(L.evalQ(role, *f(m, role, ph)))
        return {k: np.concatenate([a[k] for a in o]) for k in o[0]}
    def full(name, fq, fz, n):
        a = Q(fq, n, True); b = Q(fq, n, False); c = L.evalZ(*fz(min(n, 6000))); r = {k: (a[k].mean(), a[k].std(), len(a[k])) for k in ("A", "up", "down")}; r["G"] = (b["G"].mean(), b["G"].std(), len(b["G"])); r["A, phases"] = (b["A"].mean(), b["A"].std(), len(b["A"])); r.update({k: (v.mean(), v.std(), len(v)) for k, v in c.items()}); res[name] = r
        print(f"{name:34s} " + "  ".join(f"{k} {m:.4f}+-{s/c**.5:.4f} [{s:.3f}]" for k, (m, s, c) in r.items()), f" s {time.time()-t0:.0f} MB {peak():.0f}", flush=True)
    print(f"{N} sites ({key}), doping {dl}: mean +- error [width of one shot]")
    full("R resonating", L.R_Q, L.R_Z, nR)
    full("R, labels thrown away (d dephased)", lambda m, r, p: L.R_Q(m, r, p, "d fixed"), lambda m: (lambda a: (a[0], a[1], L.signs((N, m))))(L.config(m)), nR)
    full("C4 mixture of packings", lambda m, r, p: L.R_Q(m, r, p, "mixture"), lambda m: (lambda a: (a[0], a[1], L.signs((N, m))))(L.config(m)), n)
    full("C1 bound pairs, one covering", lambda m, r, p: L.P_Q(m, r, p, dl), lambda m: L.P_Z(m, dl), n)
    full("C2 holes on 120 degree order", L.M_Q, L.M_Z, n)
    a = L.P_Z(min(n, 3000), dl); print(f"C1 with all labels left alone in (|0>+|1>)/sqrt2, all label readings +: six {L.evalZ(a[0], a[1], np.ones((N, a[0].shape[1])))['six'].mean():.4f}  (so setting L is needed)")
    L.free_lab = {}
    for dh in ((.07, .085) if dl == .1 else ()):
        L.free_lab[dh] = Lab(key, dh, rng); h0 = np.mean([len(e) for _, e in L.cover(4000, dh)]) / N; p = (dl - h0) / (1 - h0)
        if p > 0: full(f"C6 free holes {h0:.3f} + pairs p {p:.3f}", lambda m, r, ph: L.P_Q(m, r, ph, p, dh), lambda m: L.P_Z(m, p, dh), n)
    if key == 24 and dl == .1:      # exact sums: A .0697, E .513; Mix: 0
        for st, k, v in (("R resonating", "A", .0697), ("R resonating", "empty", .5132), ("C4 mixture of packings", "A", 0.), ("C4 mixture of packings", "six", 0.), ("R, labels thrown away (d dephased)", "down", 0.)): m, sd, c = res[st][k]; assert abs(m - v) < 5 * sd / c ** .5, (st, k, m, v)
    a = res["R resonating"]; n5 = lambda k, b: (5 * max(a[k][1], b[k][1]) / max(abs(a[k][0] - b[k][0]), 1e-9)) ** 2
    for name, b in res.items():
        if name[0:2] != "R ": print(f"   shots for 5 widths, R against {name}: " + ", ".join(f"{k} {min(n5(k, b), 999999):.0f}" for k in ("A", "down", "G", "empty", "far", "six", "holes")))
if __name__ == "__main__": a = sys.argv; run(int(a[1]), float(a[2]), int(a[3]), int(a[4]), int(a[5]))
