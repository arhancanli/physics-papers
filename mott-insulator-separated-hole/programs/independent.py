# independent.py: checks written from the statements of the paper, without the other two programs. Python 3, numpy. Every part has a control that must fail.
# State of the soluble model: dict {(a, occ): amplitude}; a = tuple of arrows (vertex to which each edge points),
# occ = tuple of two-bit numbers (bit 0 up, bit 1 down) for each edge, fermion order (edge, up<down), edge-major.
import itertools, math, random, resource, sys
import numpy as np
random.seed(5); np.random.seed(5); bad = 0
def rep(name, ok, extra=""):
    global bad
    bad += (not ok); print(("ok     " if ok else "WRONG  ") + name, extra, flush=True)

# ---------------- 1. order two against the exact spectrum, whole Fock space ----------------
def ops(n):
    M = 2*n; d = 1 << M; idx = np.arange(d); cs = []
    for m in range(M):
        occ = (idx >> m) & 1; src = idx[occ == 1]
        par = np.array([bin(x & ((1 << m)-1)).count("1") & 1 for x in src])
        c = np.zeros((d, d)); c[src ^ (1 << m), src] = 1-2*par; cs.append(c)
    return cs
n = 4; cs = ops(n); d = 1 << (2*n)
cnt = np.array([[(x >> (2*i) & 1)+(x >> (2*i+1) & 1) for x in range(d)] for i in range(n)])
t = {(0,1):1.0,(1,2):.83,(0,2):.71,(2,3):.64,(1,3):.52}          # two triangles: not bipartite
V = sum(w*sum(cs[2*i+s].T@cs[2*j+s] + cs[2*j+s].T@cs[2*i+s] for s in (0,1)) for (i,j), w in t.items())
K = 0.5*((cnt-1)**2).sum(0); Ntot = cnt.sum(0)
sp = [np.array([[0,1],[1,0]])/2, np.array([[0,-1j],[1j,0]])/2, np.diag([1,-1])/2]
def site(op, i): return np.kron(np.kron(np.eye(2**i), op), np.eye(2**(n-1-i)))
Hs = sum(4*w*w*(sum(site(s,i)@site(s,j) for s in sp) - .25*np.eye(2**n)) for (i,j), w in t.items()).real
eh = np.linalg.eigvalsh(Hs); err = []; errc = []; lo = []; up = []
for U in (40., 80., 160.):
    H = V+np.diag(U*K); E = {}
    for N in range(2*n+1):
        ix = np.where(Ntot == N)[0]; E[N] = np.linalg.eigvalsh(H[np.ix_(ix, ix)])
    low = np.sort(np.concatenate(list(E.values())))[:2**n]
    err.append(np.abs(U*low-eh).max()); errc.append(np.abs(U*low-eh/2).max())
    lo.append(min(E[N][0]-E[n][0]-abs(N-n)*U/2 for N in range(2*n+1) if N != n)); up.append(max(E[n+1][0], E[n-1][0])-E[n][0]-U/2)
rep("1 sixteen lowest levels of the whole Fock space times U -> sum 4t^2(S.S-1/4), error falls fourfold", err[2] < .01 and 3.5 < err[0]/err[1] < 4.5 and 3.5 < err[1]/err[2] < 4.5, np.round(err, 5))
rep("1 CONTROL coupling 2t^2 instead of 4t^2 stays wrong", min(errc) > .5, np.round(errc, 3))
rep("1 E(N0+M)-E0-|M|U/2 between two constants for U=40,80,160", min(lo) > -8 and max(up) < 8 and abs(lo[2]-lo[1]) < .1, (np.round(lo, 3), np.round(up, 3)))
# left factor: iota(sigma)=2(S+eta); commutes with Q but not with N; compressed by P it commutes with N
u, dn = cs[0], cs[1]; I = np.eye(d); nn = u.T@u+dn.T@dn; Q = (nn-I)@(nn-I); P = I-Q
Sp, Et = u.T@dn, u.T@dn.T
ip = Sp+Et; iz = (u.T@u-dn.T@dn)+(nn-I)*1.0
ok = np.allclose(ip@ip, 0) and np.allclose(ip@ip.T+ip.T@ip, I) and np.allclose(iz@iz, I) and np.allclose(iz@ip, -ip@iz) and np.allclose(ip@Q, Q@ip)
rep("1 left factor: unital Pauli algebra, commutes with Q", ok)
rep("1 left factor does NOT conserve the electron number; compressed by P it does", np.abs(ip@nn-nn@ip).max() > .5 and np.allclose(P@ip@P@nn, nn@P@ip@P))
# inequality (2): K + lam D1 + lam^2 D2 >= lam^2 iota(H_*) + (1/2 - C lam) N_Q, D_j from one Schrieffer-Wolff step
def bond(i, j, w): return w*sum(cs[2*i+s].T@cs[2*j+s]+cs[2*j+s].T@cs[2*i+s] for s in (0, 1))
def PX(X): return np.diag(np.all([cnt[i] == 1 for i in X], axis=0)*1.0)
B = {b: bond(*b, w) for b, w in t.items()}; KK = {b: np.diag(.5*((cnt[b[0]]-1)**2+(cnt[b[1]]-1)**2)) for b in t}
S1 = {b: -(B[b]@PX(b))+(B[b]@PX(b)).T for b in t}
D1 = sum((np.eye(d)-PX(b))@B[b]@(np.eye(d)-PX(b)) for b in t); D2 = np.zeros((d, d)); com = lambda a, b: a@b-b@a
for b in t:
    for c in t:
        if set(b) & set(c):
            A = com(B[b], S1[c])+.5*com(com(KK[b], S1[b]), S1[c]); p = PX(set(b) | set(c)); D2 += p@A@p+(np.eye(d)-p)@A@(np.eye(d)-p)
def tau(i):   # 2(S+eta) at site i as real matrices x, z and i*y
    u, v = cs[2*i], cs[2*i+1]; pl = u.T@v+u.T@v.T; z = (u.T@u-v.T@v)+(u.T@u+v.T@v-np.eye(d))
    return pl+pl.T, pl-pl.T, z
T4 = [tau(i) for i in range(n)]
iH = sum(w*w*(T4[i][0]@T4[j][0]-T4[i][1]@T4[j][1]+T4[i][2]@T4[j][2]-np.eye(d)) for (i, j), w in t.items())
Pall = PX(range(n)); NQ = np.diag(((cnt-1)**2).sum(0)*1.0)
rep("1 P D2 P = P iota(H_*) P and P D1 P = 0", np.abs(Pall@(D2-iH)@Pall).max() < 1e-12 and np.abs(Pall@D1@Pall).max() < 1e-12)
f = lambda lam, C: np.linalg.eigvalsh(np.diag(K)+lam*D1+lam**2*(D2-iH)-(.5-C*lam)*NQ)[0]
rep("1 inequality (2) with C=8 for lam=1/20,1/40,1/80 on the whole Fock space", min(f(l, 8) for l in (.05, .025, .0125)) > -1e-10)
rep("1 CONTROL with C=0 it fails: holes hop at first order", max(f(l, 0) for l in (.05, .025, .0125)) < -.01)
del B, KK, S1, D1, D2, T4, iH
del cs, V, Hs

# ---------------- 2. one site, tetrahedra ----------------
S3 = [0, .5, -.5, 0]; nel = [0, 1, 1, 2]
def turn(occs, full=True):
    s = sum(S3[o] for o in occs); q = sum(nel[o]-1 for o in occs); return round(math.cos(2*math.pi*s)*(math.cos(math.pi*q) if full else 1))
rep("2 one site: full turn times charge parity = -1 on all four states", all(turn([o]) == -1 for o in range(4)))
rep("2 tetrahedra: +1 on all 256 states, whatever number of electrons: no separation in the 32-site cell", all(turn(o) == 1 for o in itertools.product(range(4), repeat=4)))
rep("2 CONTROL the full turn alone is not a constant", len({turn(o, False) for o in itertools.product(range(4), repeat=4)}) == 2)

# ---------------- 3. soluble model on trivalent graphs ----------------
class G:
    def __init__(s, edges, nv, faces=()):   # edge (u,v); v=-1: dangling
        s.E = edges; s.nv = nv; s.at = [[e for e, x in enumerate(edges) if v in x] for v in range(nv)]
        s.idx = {frozenset(x): e for e, x in enumerate(edges) if -1 not in x}
        s.F = [[s.idx[frozenset((f[i], f[(i+1) % len(f)]))] for i in range(len(f))] for f in faces]; s.FV = [sorted(set(f)) for f in faces]
    def into(s, a, v): return [e for e in s.at[v] if a[e] == v]
    def flip(s, a, g):
        a = list(a)
        for e in g: a[e] = s.E[e][0]+s.E[e][1]-a[e]
        return tuple(a)
def loc(gr, a, vs, free):
    """spin vector of the electrons whose arrows point into vs: pairs in singlets, free spin = lowest edge of an odd vertex; None if parity is wrong"""
    vec = {(): 1.0}
    for v in vs:
        inn = gr.into(a, v)
        if (len(inn) % 2 == 1) != (v in free): return None
        if len(inn) % 2: vec = {k+((inn[0], free[v]),): c for k, c in vec.items()}; inn = inn[1:]
        if inn:
            e, f = inn; r = 1/math.sqrt(2)
            vec = {k+w: c*s for k, c in vec.items() for w, s in ((((e, 1), (f, 2)), r), (((e, 2), (f, 1)), -r))}
    return {tuple(sorted(k)): c for k, c in vec.items()}
def add(o, k, c):
    o[k] = o.get(k, 0)+c
def clean(o): return {k: c for k, c in o.items() if abs(c) > 1e-12}
def transport(gr, st, g, vs, old, new, sgn=None):
    """even operator: |a+g> L'(a+g;new) <L(a;old)| <a| on the electrons that belong to vs"""
    o = {}; cache = {}
    for (a, occ), c in st.items():
        if a not in cache:
            L = loc(gr, a, vs, old); b = gr.flip(a, g); M = loc(gr, b, vs, new) if L is not None else None
            cache[a] = (L, M, b, sorted({e for v in vs for e in gr.into(a, v)}))
        L, M, b, sites = cache[a]
        if L is None or M is None: continue
        amp = L.get(tuple((e, occ[e]) for e in sites), 0)
        if not amp: continue
        if sgn is not None: amp *= sgn(a)
        for k, m in M.items():
            x = list(occ)
            for e, s in k: x[e] = s
            add(o, (b, tuple(x)), c*amp*m)
    return clean(o)
def ferm(st, v, gr, mode, dag, sign=True):   # sum_e F_{v,e} c_{e,mode} (or c*)
    o = {}
    for (a, occ), c in st.items():
        inn = gr.into(a, v)
        if len(inn) % 2 == 0: continue
        e = inn[0]; b = 1 << mode
        if bool(occ[e] & b) == dag: continue
        par = sum(nel[x] for x in occ[:e])+(occ[e] & (b-1)); x = list(occ); x[e] ^= b
        add(o, (a, tuple(x)), c*((-1)**par if sign else 1))
    return o
def dot(x, y): return sum(c*y.get(k, 0) for k, c in x.items())
def nrm(x): return math.sqrt(dot(x, x))
def diff(x, y): return math.sqrt(sum((x.get(k, 0)-y.get(k, 0))**2 for k in set(x) | set(y)))
def full(gr, a, free):
    L = loc(gr, a, range(gr.nv), free); return {(a, tuple(dict(k).get(e, 1) for e in range(len(gr.E)))): c for k, c in L.items()}
def orbit(gr, odd, free):
    o = {}; cnt = 0
    for a in itertools.product(*gr.E):
        if all((len(gr.into(a, v)) % 2 == 1) == (v in odd) for v in range(gr.nv)):
            cnt += 1
            for k, c in full(gr, a, free).items(): add(o, k, c)
    return {k: c/math.sqrt(cnt) for k, c in o.items()}
def W(gr, st, h): return transport(gr, st, gr.F[h], gr.FV[h], {}, {})
def C(gr, st, v): return transport(gr, st, (), [v], {}, {})
def counted(gr, a, D): return [e for e in range(len(gr.E)) if a[e] in D]
def disc(gr, st, D):   # (charge, S3, |S-|^2, |S+|^2, Gamma, boundary signs) or None for no eigenvector
    vals = set()
    for (a, occ), c in st.items():
        cc = counted(gr, a, D); vals.add((sum(nel[occ[e]]-1 for e in cc), sum(S3[occ[e]] for e in cc), turn([occ[e] for e in cc]), (-1)**len(cc)))
    lad = []
    for frm, to in ((1, 2), (2, 1)):
        o = {}
        for (a, occ), c in st.items():
            for e in counted(gr, a, D):
                if occ[e] == frm: x = list(occ); x[e] = to; add(o, (a, tuple(x)), c)
        lad.append(round(dot(o, o), 9))
    return (*next(iter(vals)), *lad) if len(vals) == 1 else None
cube = G([tuple(sorted((v, v ^ (1 << b)))) for v in range(8) for b in range(3) if v < v ^ (1 << b)], 8,
         [[s*(1 << c) ^ w for w in (0, 1 << a, (1 << a) | (1 << b), 1 << b)] for a, b, c in ((0,1,2),(1,2,0),(0,2,1)) for s in (0, 1)])
Om = orbit(cube, (), {})
rep("3 cube: ground state obeys all triangle and face conditions", max([diff(Om, C(cube, Om, v)) for v in range(8)]+[diff(Om, W(cube, Om, h)) for h in range(6)]) < 1e-9, len(Om))
x, y = 0, 7; res = []; good = True
for spin in (1, 2):
    Psi = orbit(cube, (x, y), {x: 1, y: spin}); Phi = ferm(Psi, x, cube, 0, False); Dou = ferm(Psi, x, cube, 1, True)
    for st, q in ((Phi, -1), (Dou, 1)):
        good &= abs(nrm(st)-1) < 1e-9
        for D in itertools.chain.from_iterable(itertools.combinations(range(8), r) for r in range(1, 8)):
            r = disc(cube, st, D)
            if r is None: good = False; continue
            Q, s3, Ga, bd, m, p = r; iny = y in D; s = .5 if spin == 1 else -.5
            good &= Q == q*(x in D) and abs(s3-s*iny) < 1e-9 and Ga == bd == (-1)**((x in D)+(y in D)) and abs(m-(iny and spin == 1)) < 1e-9 and abs(p-(iny and spin == 2)) < 1e-9
        far = [v for v in range(8) if v not in (x, y) and not set(cube.at[v]) & (set(cube.at[x]))]
        good &= max(diff(st, C(cube, st, v)) for v in far) < 1e-9
rep("3 hole and added electron at x, spin at y: charge, spin 1/2, full turn for all 254 sets D, norm, conditions elsewhere", good)
Psi = orbit(cube, (x, y), {x: 1, y: 1}); r = disc(cube, Psi, (x,))
rep("3 CONTROL without removing the electron the set {x} has spin 1/2 and no charge", r[0] == 0 and abs(r[1]-.5) < 1e-9)
h0 = ferm(orbit(cube, (0, 1), {0: 1, 1: 1}), 0, cube, 0, False)
c0 = {}   # bare electron operator c_{e,up}, e=(0,1), on the ground state
for (a, occ), c in Om.items():
    if occ[0] & 1: z = list(occ); z[0] ^= 1; add(c0, (a, tuple(z)), c)
rD = [disc(cube, c0, D) for D in ((0, 1, 2, 3), (4, 5, 6, 7), (0, 1))]
rep("3 CONTROL bare hole c_e|0>: sets around it have Gamma=+1 (charge -1, half-odd spin), nothing separated", all(r and r[2] == 1 for r in rD) and rD[0][0] == -1 and abs(abs(rD[0][1])-.5) < 1e-9)

# ---------------- 4. strings: free in the soluble liquid, confined in a fixed bond pattern ----------------
def paths(s, e, used=()):
    if s == e: yield []; return
    for ed in cube.at[s]:
        w = sum(cube.E[ed])-s
        if w not in used and w != s:
            for p in paths(w, e, used+(s,)): yield [ed]+p
xp, yy = 0, 7; gs = list(paths(xp, yy))
def T(st, g, sx, sy): return transport(cube, st, g, sorted({v for e in g for v in cube.E[e]}), {}, {xp: sx, yy: sy})
base = T(Om, gs[0], 1, 2); dmax = max(diff(base, T(Om, g, 1, 2)) for g in gs)
rep("4 liquid: all simple paths from 0 to 7 give the same unit vector", dmax < 1e-9 and abs(nrm(base)-1) < 1e-9, "%d paths, lengths %s" % (len(gs), sorted({len(g) for g in gs})))
viol = [v for v in range(8) if diff(base, C(cube, base, v)) > 1e-9]
rep("4 liquid: only the two end triangles violate a triangle condition", viol == [0, 7])
a0 = min(a for (a, o) in Om); Vbc = full(cube, a0, {}); tab = {}
for g in gs:
    st = T(Vbc, g, 1, 2); tab.setdefault(len(g), set()).add(sum(all(a[e] != a0[e] for (a, o) in st) for e in range(12)))
rep("4 MUST FAIL for the theorem: fixed bond pattern (valence bond crystal): violated bond conditions = length of the string", all(s == {k} for k, s in tab.items()), tab)
rep("4 ... and the state depends on the path: the string cannot be moved", min(diff(T(Vbc, gs[0], 1, 2), T(Vbc, g, 1, 2)) for g in gs[1:]) > 1)

# ---------------- 5. exchange signs on a spider with three arms of length two ----------------
# vertices: 0 centre i; 1,2,3 middle; 4,5,6 ends j,k,l; dangling edges make every vertex trivalent
ed = [(0,1),(0,2),(0,3),(1,4),(2,5),(3,6),(1,-1),(2,-1),(3,-1),(4,-1),(4,-1),(5,-1),(5,-1),(6,-1),(6,-1)]; sp3 = G(ed, 7)
arm = {4: ([0, 3], [0, 1, 4], 0), 5: ([1, 4], [0, 2, 5], 1), 6: ([2, 5], [0, 3, 6], 2)}
def tr(st, a, b, flux):   # free spin up from b to a; one of a,b is the centre
    leg = b if a == 0 else a; g, vs, k = arm[leg]
    return transport(sp3, st, g, vs, {b: 1}, {a: 1}, (lambda p: 1 if p[(k+1) % 3] == 0 else -1) if flux else None)
def hop(st, a, b, flux, kind):
    if kind == "spinon": return tr(st, a, b, flux)
    mode, sign = {"holon": (0, True), "added electron": (1, True), "no fermion signs": (0, False)}[kind]; rem = kind == "added electron"
    return ferm(tr(ferm(st, b, sp3, mode, not rem, sign), a, b, flux), a, sp3, mode, rem, sign)
out = {}
for kind in ("spinon", "holon", "added electron", "no fermion signs"):
    for flux in (0, 1):
        vals = set()
        for _ in range(60):
            while True:
                a = tuple(random.choice(e) for e in ed)
                if all((len(sp3.into(a, v)) % 2 == 1) == (v in (4, 6)) for v in range(7)): break
            st = full(sp3, a, {4: 1, 6: 1})
            if kind != "spinon":
                mode = 1 if kind == "added electron" else 0
                for v in (6, 4): st = ferm(st, v, sp3, mode, kind == "added electron", kind != "no fermion signs")
            A = hop(hop(hop(st, 0, 4, flux, kind), 5, 0, flux, kind), 0, 6, flux, kind); B = hop(hop(hop(st, 0, 6, flux, kind), 5, 0, flux, kind), 0, 4, flux, kind)
            r = dot(A, B)/dot(B, B); vals.add(round(r, 9) if diff(A, {k: r*c for k, c in B.items()}) < 1e-9 and abs(nrm(A)-1) < 1e-9 else None)
        out[kind, flux] = vals
want = {"spinon": 1, "holon": -1, "added electron": -1, "no fermion signs": 1}
rep("5 exchange signs, 60 patterns each: holon and added electron opposite to spinon, without and with flux", all(out[k, f] == {float(w*(1-2*f))} for k, w in want.items() for f in (0, 1) if k != "no fermion signs"), {k: v for k, v in out.items()})
rep("5 CONTROL dropping the fermion signs removes the difference", out["no fermion signs", 0] == {1.0} and out["no fermion signs", 1] == {-1.0})
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1 << 20 if sys.platform == "darwin" else 1 << 10)
print("peak MB %.0f" % mb); print("RESULT", "ALL PASSED" if not bad else "FAILED %d" % bad); sys.exit(bad > 0)
