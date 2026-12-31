"""Last two columns of Table 2, Table 3, Figure 1 and the numbers of Section 5.  FLOATING POINT.  usage: paths.py"""
from ring import *
KEYS = ("butadiene", "ethenes", "hexatriene", "dielsalder")
def allring(name, S): n = len(REACTIONS[name][0]); return Ring(n, n // 2, S)
print("largest lam for which condition (3.1) holds at all s = 0, .05, ..., 1 (.1 for the ring of 8); smallest whole factor on K at which the ordering fails somewhere on s = .05, ..., .95")
for name in KEYS + ("octatetraene",):
    big = name == "octatetraene"
    for S in ((0,) if big else (0, 1)):
        o = allring(name, S); out = []
        for r in (1.40, 1.80):
            V = ppp(o, r); best = 1.5; at = 0
            for s in np.linspace(1, 0, 11 if big else 21):
                t, K = path(name, s); f = lambda l: star(o, t, l * K, V) >= 1
                if f(best): continue
                lo, hi = 0., best
                while hi - lo > 2e-4: m = (lo + hi) / 2; lo, hi = (m, hi) if f(m) else (lo, m)
                best, at = lo, s
            fail = None
            if not big: fail = next((k for k in range(2, 41) if any(spin(o, t, k * K, V, o.allowed)[0] >= spin(o, t, k * K, V, -o.allowed)[0] for t, K in (path(name, s) for s in np.linspace(.05, .95, 19)))), None)
            out.append("r=%.2f lam %.3f (at s=%.2f) misses by %.1f, ordering fails at %s" % (r, best, at, 1 / best, fail))
        print("%-13s S=%d | %s" % (name, S, " | ".join(out)), flush=True)
o = Ring(4, 2, 0); W = 8. * (o.occ == 2).sum(1); lo, hi = 0., 1.
while hi - lo > 1e-6: m = (lo + hi) / 2; lo, hi = (m, hi) if star(o, np.ones(4), m * np.ones(4), W, 0.) >= 1 else (lo, m)
th = lo; lo, hi = 0., .3
while hi - lo > 1e-6: m = (lo + hi) / 2; lo, hi = (m, hi) if spin(o, np.ones(4), m * np.ones(4), W, -1, xx=0.)[0] < spin(o, np.ones(4), m * np.ones(4), W, 1, xx=0.)[0] else (lo, m)
print("ring of 4, 4 electrons, t=1, U=8: condition (3.1) up to K = %.4f, ordering of the lowest singlets fails from K = %.4f" % (th, lo))
print("barriers in eV, S = 0, bond 1.40 A: highest point of the path minus start (allowed, forbidden)")
for name in KEYS:
    o = allring(name, 0); V = ppp(o, 1.40); s_ = np.linspace(0, 1, 101); row = []
    for lab, v, x, l in (("no repulsion", 0 * V, 0., 0.), ("repulsion", V, XX, 0.), ("repulsion and exchange", V, XX, 1.)):
        E = np.array([[spin(o, *(lambda t, K: (t, l * K, v, eta))(*path(name, s)), xx=x)[0] for s in s_] for eta in (o.allowed, -o.allowed)]); row.append("%s %.2f %.2f" % (lab, E[0].max() - E[0, 0], E[1].max() - E[1, 0]))
        if name in ("butadiene", "hexatriene") and lab != "repulsion":
            for k, w in enumerate(("allowed", "forbidden")): print("FIG %s|%s|%s|" % (name, lab, w) + " ".join("(%.3f,%.3f)" % (s, e - E[k, 0]) for s, e in list(zip(s_, E[k]))[::2]))
    print("%-11s" % name, " | ".join(row), flush=True)
print("first excited singlet, s = .05, ..., .95: number of points where it is NOT lower on the thermally forbidden ring; numbers of the paper, bond 1.40/1.80 A, lam = 0/1; then Hubbard repulsion 2 and 4 times 2.4 eV")
for name in KEYS:
    o = allring(name, 0); dd = (o.occ == 2).sum(1) * T0; out = []
    for lab, V, l, x in (("1.40/0", ppp(o, 1.4), 0, XX), ("1.40/1", ppp(o, 1.4), 1, XX), ("1.80/0", ppp(o, 1.8), 0, XX), ("1.80/1", ppp(o, 1.8), 1, XX), ("U=2", 2 * dd, 0, 0.), ("U=4", 4 * dd, 0, 0.)):
        bad = 0
        for s in np.linspace(.05, .95, 19): t, K = path(name, s); bad += spin(o, t, l * K, V, -o.allowed, 2, x)[1] >= spin(o, t, l * K, V, o.allowed, 2, x)[1] - 1e-9
        out.append("%s: %d" % (lab, bad))
    print("%-11s" % name, ", ".join(out), "of 19", flush=True)
print("peak %.0f MB" % peak()); print("RESULT ok")
