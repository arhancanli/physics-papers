"""Own check of the statement: all gates on 12 sites, every claim of the two theorems, controls that must fail; 24 sites by sampled paths (see noise.py)."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from state import *
class Vec:       # sparse state vector, keys of up to 64 qubits
    def __init__(s, k=None, a=None): s.k = np.zeros(1, U) if k is None else k; s.a = np.ones(1) if a is None else a
    def b(s, q): return ((s.k >> U(q)) & U(1)).astype(np.int8)
    def merge(s, k, a):
        o = np.argsort(k, kind="stable"); k = k[o]; a = a[o]; f = np.r_[True, k[1:] != k[:-1]]; i = np.flatnonzero(f); a = np.add.reduceat(a, i); k = k[i]; m = abs(a) > 1e-13; s.k = k[m]; s.a = a[m]
    def rot(s, t, th):      # th: angle per term
        c = np.cos(th / 2); q = np.sin(th / 2); b = s.b(t); s.merge(np.r_[s.k, s.k ^ U(1 << t)], np.r_[s.a * c, s.a * np.where(b, -q, q)])
    def gate(s, g):
        if g[0] == "ry": s.rot(g[1], np.full(len(s.k), g[2]))
        elif g[0] == "zy": s.rot(g[2], g[3] * (1. - 2. * s.b(g[1])))
        elif g[0] == "cx": s.k = s.k ^ (s.b(g[1]).astype(U) << U(g[2]))
        else: s.a = s.a * (1. - 2. * (s.b(g[1]) & s.b(g[2])))
    def readx(s, q, rng, want=None):   # result r = 0, 1 of X on qubit q; the qubit is then removed (set to 0)
        b = s.b(q); k = s.k & ~U(1 << q); out = []
        for r in (0, 1):
            v = Vec(); v.merge(k, s.a * np.where((b == 1) & (r == 1), -1., 1.) / math.sqrt(2)); out.append(((abs(v.a) ** 2).sum(), v))
        r = int(rng.random() * (out[0][0] + out[1][0]) >= out[0][0]) if want is None else want; s.k, s.a = out[r][1].k, out[r][1].a / math.sqrt(out[r][0]); return r
def ov(a, b):
    i = np.searchsorted(b.k, a.k); i[i == len(b.k)] = 0; return (a.a * b.a[i] * (b.k[i] == a.k)).sum() / math.sqrt((a.a ** 2).sum() * (b.a ** 2).sum())
def bits(v, N, q): return np.array([v.b(q * N + x) for x in range(N)])
if __name__ == "__main__":
    rng = np.random.default_rng(5); T = Kagome(12); N = 12
    for dl in (.1, .3):
        y = find_y(T, dl); w = weights(T, y); C = circuit(T, y); v = Vec()
        for g in flat(C): v.gate(g)
        n, d, s, h = (bits(v, N, q) for q in range(4)); A = amp(T, w, n, s, d); H = (h == (d & s)).all()
        print(f"12 sites, doping {dl}, y {y:.4f}: two-qubit gates {two(C)}, layers {depth(C)[0]}, terms {len(v.k)}, helper = d s: {H}, overlap with the formula {(A * v.a).sum() / math.sqrt((A**2).sum()):.12f}, norm of the formula {(A**2).sum():.12f}; MB {peak():.0f}")
        bad = Vec()
        for g in flat(circuit(T, y, False)): bad.gate(g)
        print(f"   control, sign gates left out: overlap {ov(bad, v):.4f}"); assert H and abs(abs((A * v.a).sum()) / math.sqrt((A**2).sum()) - 1) < 1e-9 and abs(ov(bad, v)) < .5
        a_b = [w[x, k] * w[z, k] / w[x, 2] / w[z, 2] for x, z, k in T.bonds]
        res = []
        for trial in range(6):
            q = Vec(v.k.copy(), v.a.copy()); setting = "ZQ"[trial % 2]; r = trial % 3; role2 = [x for x in range(N) if x % 3 != r] if setting == "Q" else []
            for x in role2: q.gate(("cx", x, 2 * N + x))
            m = [q.readx(3 * N + x, rng) for x in range(N)]
            # spins are read along Z: the sign correction is a function of the term; apply it to the label reading = Z on d for the terms with that spin
            sg = np.ones(len(q.k))
            for x in range(N):
                use = m[x] * ((1 - q.b(2 * N + x)) if x in role2 else q.b(2 * N + x)); sg *= 1. - 2. * (use & q.b(N + x))
            raw = Vec(q.k.copy(), q.a.copy()); q.a = q.a * sg
            ideal = Vec(v.k & U((1 << 3 * N) - 1), A.copy())
            for x in role2: ideal.gate(("cx", x, 2 * N + x))
            o = np.argsort(ideal.k); ideal.k = ideal.k[o]; ideal.a = ideal.a[o]; o1 = ov(q, ideal); o0 = ov(raw, ideal)
            for x in role2: q.gate(("cx", x, 2 * N + x))
            o = np.argsort(q.k); q.k = q.k[o]; q.a = q.a[o]
            t = [1 - 2 * q.readx(N + x, rng) for x in range(N)]    # label readings
            # particles now: compare with prod (1 + c f+) exp(B_t)|0> through B_t Psi = K Psi, and the amplitudes one by one
            kap = [1 if k == 0 else t[x] * t[z] for x, z, k in T.bonds]; out = Vec(np.zeros(0, U), np.zeros(0)); KK = []; FF = []
            for i in T.valid:
                x, z, k = T.bonds[i]; e = (q.b(x) | q.b(z)) == 0; kk = q.k[e] | U((1 << x) | (1 << z)); f = a_b[i] * kap[i] / math.sqrt(2) * q.a[e]
                out.k = np.r_[out.k, kk | U(1 << (2 * N + z)), kk | U(1 << (2 * N + x))]; out.a = np.r_[out.a, f, -f]
            tmp = Vec(); tmp.merge(out.k, out.a); out = tmp; i = np.searchsorted(out.k, q.k); i[i == len(out.k)] = 0; Bq = np.where(out.k[i] == q.k, out.a[i], 0.)
            # K = number of pairs outside the root: eigenvalue of the component; total occupation = 2K + root unpaired, not diagonal: test with the generating identity
            no = sum(q.b(x).astype(int) for x in range(N)); res.append((o1, o0, (Bq * q.a).sum(), (out.a ** 2).sum(), q, t, kap, out))
            # Psi = prod_r(1+c f+) exp(B)|0>: build it by a second route and compare
            p = Vec(); tot = Vec(); 
            for j in range(1, N // 2 + 1):
                nk = []; na = []
                for i in T.valid:
                    x, z, k = T.bonds[i]; e = (p.b(x) | p.b(z)) == 0; kk = p.k[e] | U((1 << x) | (1 << z)); f = a_b[i] * kap[i] / math.sqrt(2) / j * p.a[e]; nk += [kk | U(1 << (2 * N + z)), kk | U(1 << (2 * N + x))]; na += [f, -f]
                p = Vec(); p.merge(np.concatenate(nk), np.concatenate(na)); 
                if len(p.k) == 0: break
                tot.merge(np.r_[tot.k, p.k], np.r_[tot.a, p.a])
            Kmean = None
            for x in T.up[0]:
                e = tot.b(x) == 0; tot.merge(np.r_[tot.k, tot.k[e] | U(1 << x)], np.r_[tot.a, tot.a[e] * w[x, 0] / w[x, 2]])
            kap0 = Vec(tot.k, tot.a); res[-1] += (ov(q, kap0),)
        print("   six readings: overlap after the software correction " + " ".join(f"{r[0]:.10f}" for r in res)); print("   without the correction " + " ".join(f"{r[1]:.4f}" for r in res))
        print("   state after the label reading against prod(1 + c f+) exp(B_t)|0>: " + " ".join(f"{abs(r[8]):.10f}" for r in res))
        print("   sum a kappa <b+> = <K>: " + " ".join(f"{r[2]:.4f}" for r in res) + "; <B+ B> = <K^2>: " + " ".join(f"{r[3]:.4f}" for r in res))

        assert all(abs(abs(r[0]) - 1) < 1e-9 and abs(abs(r[8]) - 1) < 1e-9 and abs(r[1]) < .5 for r in res)
        for r in res:      # N_down in the state after the reading, against the two sum rules
            q = r[4]; nd = sum((q.b(2 * N + x) == 1).astype(int) for x in range(N)); assert abs((nd * q.a ** 2).sum() - r[2]) < 1e-8 and abs((nd ** 2 * q.a ** 2).sum() - r[3]) < 1e-8
        # complete shots from the circuit: helpers, labels, particles read; software correction; same evaluation as on a machine
        if dl == .1:
            ns = int(sys.argv[1]) if len(sys.argv) > 1 else 300; S0 = {"corrected": [], "helper results ignored": [], "label results ignored (up bonds only count)": []}; W0 = []; W1 = []
            from paths import gweights
            for j in range(ns):
                r = j % 3; q = Vec(v.k.copy(), v.a.copy()); role2 = [x for x in range(N) if x % 3 != r]
                for x in role2: q.gate(("cx", x, 2 * N + x))
                sb = (q.k >> U(2 * N)) & U((1 << N) - 1); c = sb[rng.choice(len(sb), p=q.a ** 2 / (q.a ** 2).sum())]; m = sb == c; q.k = q.k[m]; q.a = q.a[m]; sp = np.array([int(c) >> x & 1 for x in range(N)])
                qn = np.array([1 - 2 * q.readx(x, rng) for x in range(N)]); t = np.array([1 - 2 * q.readx(N + x, rng) for x in range(N)]); h = np.array([q.readx(3 * N + x, rng) for x in range(N)])
                tc = t * np.array([(-1) ** (h[x] * ((1 - sp[x]) if x in role2 else sp[x])) for x in range(N)]); qn = qn * (sp == 0)
                for name, tt in zip(S0, (tc, t, np.ones(N))):
                    S0[name].append(np.mean([(1 if x % 3 == r else -1) * qn[x] * qn[z] * (tt[x] * tt[z] if k else 1) for x, z, k in (T.bonds[i] for i in T.valid) if (x % 3 == r) != (z % 3 == r)]))
                q = Vec(v.k.copy(), v.a.copy()); ms = U(((1 << N) - 1) | (((1 << N) - 1) << 2 * N)); kk = q.k & ms; c = kk[rng.choice(len(kk), p=q.a ** 2 / (q.a ** 2).sum())]; m = kk == c; q.k = q.k[m]; q.a = q.a[m]
                nn = np.array([int(c) >> x & 1 for x in range(N)]); sp = np.array([int(c) >> (2 * N + x) & 1 for x in range(N)]); t = np.array([1 - 2 * q.readx(N + x, rng) for x in range(N)]); h = np.array([q.readx(3 * N + x, rng) for x in range(N)]); g = gweights(T, w, nn[:, None], sp[:, None])[:, 0]
                W0.append(sum(g[i] * np.prod([t[x] * (-1) ** (h[x] * sp[x]) for x in hx]) for i, hx in enumerate(T.hexa))); W1.append(sum(g[i] * np.prod([t[x] for x in hx]) for i, hx in enumerate(T.hexa)))
            print(f"   {ns} complete shots of each setting, pair signal: " + "; ".join(f"{k} {np.mean(a):.4f}+-{np.std(a)/ns**.5:.4f}" for k, a in S0.items()) + f"; six labels: corrected {np.mean(W0):.4f}+-{np.std(W0)/ns**.5:.4f}, helper results ignored {np.mean(W1):.4f}+-{np.std(W1)/ns**.5:.4f}; MB {peak():.0f}")
            m = lambda a: (np.mean(a), np.std(a) / ns ** .5); a = [m(v0) for v0 in S0.values()]; assert abs(a[0][0] - .0700) < 5 * a[0][1] and a[1][0] < a[0][0] and a[2][0] < a[0][0]
    print("check.py: passed")
