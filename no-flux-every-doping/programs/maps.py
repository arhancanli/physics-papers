# Tests of the finite statements for the Meissner theorem (floating point, small graphs; no part of a proof).
import itertools, math, resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng = np.random.default_rng(20270102); t0 = time.time(); bad = 0
def mem(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def check(name, ok, info=""):
    global bad
    bad += (not ok); print(("ok     " if ok else "FAILED ")+name, info, flush=True)
    if mem() > 280: print("memory limit", mem()); sys.exit(3)
# ---------------------------------------------------------------- bosons and the (pattern, hole) representation
def bosons(ns, edges, amp, n, fermi=False):
    st = [sum(1 << i for i in c) for c in itertools.combinations(range(ns), n)]; ix = {s: k for k, s in enumerate(st)}
    M = np.zeros((len(st),)*2, complex)
    for (v, w), a in zip(edges, amp):
        for s in st:
            if s >> v & 1 and not s >> w & 1:
                r = s ^ (1 << v) ^ (1 << w); lo, hi = min(v, w), max(v, w)
                sg = (-1)**bin(s >> (lo+1) & ((1 << (hi-lo-1))-1)).count("1") if fermi else 1
                M[ix[r], ix[s]] -= a*sg; M[ix[s], ix[r]] -= np.conj(a)*sg
    return M
def low(M): return np.linalg.eigvalsh(M)[0]
def graph(dims):   # open box: vertices, oriented bonds, faces as lists of (bond, sign)
    vs = list(itertools.product(*map(range, dims))); iv = {v: k for k, v in enumerate(vs)}; E = []; ie = {}
    add = lambda v, j: tuple(x+(i == j) for i, x in enumerate(v))
    for v in vs:
        for j in range(len(dims)):
            if add(v, j) in iv: ie[v, j] = len(E); E.append((iv[v], iv[add(v, j)]))
    F = [[(ie[v, i], 1), (ie[add(v, i), j], 1), (ie[add(v, j), i], -1), (ie[v, j], -1)]
         for v in vs for i in range(len(dims)) for j in range(i) if add(add(v, i), j) in iv]
    return len(vs), E, F
def torus(L, d):
    vs = list(itertools.product(range(L), repeat=d)); iv = {v: k for k, v in enumerate(vs)}
    return len(vs), [(iv[v], iv[tuple((x+(i == j)) % L for i, x in enumerate(v))]) for v in vs for j in range(d)], None
def patterns(ns, E, F, N, nh, th, eta=None, K=.7, choice=None):   # matrix on |nu,S>: nu_l = number at the head, N-1-nu_l at the tail; eta: extra phases of the moves
    good = []
    for S in itertools.combinations(range(ns), nh):
        need = [(-(v not in S)) % N for v in range(ns)]
        def rec(l, cnt, nu):
            if l == len(E):
                if all((c-n) % N == 0 for c, n in zip(cnt, need)): good.append((tuple(nu), S))
                return
            v, w = E[l]
            for x in range(N):
                c = list(cnt); c[v] += N-1-x; c[w] += x
                if all(max(e) != l or (c[z]-need[z]) % N == 0 for z in (v, w) for e in [[k for k, b in enumerate(E) if z in b]]): rec(l+1, c, nu+[x])
        rec(0, [0]*ns, [])
    ix = {g: k for k, g in enumerate(good)}; r, c, a = [], [], []; h = []
    def put(i, j, val, X):
        ph = 0. if eta is None else eta[X]*rng.uniform(-1, 1); h.append(0)
        r.extend((i, j)); c.extend((j, i)); a.extend((val*np.exp(1j*ph), np.conj(val*np.exp(1j*ph))))
    for (nu, S), k in ix.items():
        for l, (v, w) in enumerate(E):
            if v in S and w not in S:      # the hole goes v -> w, the electron w -> v, nu -> nu+1 mod N
                n2 = list(nu); n2[l] = (nu[l]+1) % N; put(ix[tuple(n2), tuple(sorted(set(S)-{v} | {w}))], k, -np.exp(1j*th[l]), l)
        for p, f in enumerate(F):
            n2 = list(nu)
            for l, s in f: n2[l] = (n2[l]+s) % N
            if choice is None: put(ix[tuple(n2), S], k, -K/4, len(E)+p)
            else:   # the electrons of the face take another path: k windings round the face, k odd under the reversed move
                pat = tuple(nu[l] if s > 0 else 1-nu[l] for l, s in f); i, j = ix[tuple(n2), S], k
                ph = choice.get(pat, 0)*sum(s*th[l] for l, s in f); z = -K/4*np.exp(1j*ph); r.extend((i, j)); c.extend((j, i)); a.extend((z, np.conj(z)))
    r += range(len(good)); c += range(len(good)); a += [K/2*len(F)]*len(good)
    return sp.csr_matrix((a, (r, c)), shape=(len(good),)*2)
def mapped(ns, E, F, N, nh, th, K=.7):   # all classes of Z_N fields: fix u=1 on a spanning tree
    comp = list(range(ns)); free = []
    for l, (v, w) in enumerate(E):
        if comp[v] == comp[w]: free.append(l)
        else: x, y = comp[v], comp[w]; comp = [x if z == y else z for z in comp]
    ev = []
    for k in itertools.product(range(N), repeat=len(free)):
        u = np.zeros(len(E)); u[free] = k; u *= 2*np.pi/N
        fl = sum(K/2*(1-np.cos(sum(s*u[l] for l, s in f))) for f in F)
        ev.append(np.linalg.eigvalsh(bosons(ns, E, np.exp(1j*(th+u)), nh))+fl)
    return np.sort(np.concatenate(ev))
ns, E, F = graph((2, 3))
for N, nh in ((2, 1), (2, 3), (2, 5), (4, 3), (6, 5)):
    th = rng.uniform(-3, 3, len(E)); M = patterns(ns, E, F, N, nh, th).toarray(); a, b = np.linalg.eigvalsh(M), mapped(ns, E, F, N, nh, th)
    check(f"B1 map, ladder 2x3, N={N}, {nh} holes, field through the faces: all {len(a)} levels", len(a) == len(b) and abs(a-b).max() < 1e-10, f"{abs(a-b).max():.1e}")
# arbitrary extra phases of every move (every choice of the paths and worse)
K = .7; worst = 9; raw = 9
for dims, N, nh in (((2, 3), 2, 3), ((2, 3), 4, 3), ((2, 2, 2), 2, 4)):
    ns, E, F = graph(dims); e0 = low(bosons(ns, E, np.ones(len(E)), nh))
    for rep in range(12 if len(dims) == 2 else 5):
        th = rng.uniform(-1, 1, len(E))*rng.choice([.3, 3]); eta = np.abs(rng.normal(size=len(E)+len(F)))*rng.choice([.1, .5, 1.5])
        M = patterns(ns, E, F, N, nh, th, eta); lo = np.linalg.eigvalsh(M.toarray())[0] if M.shape[0] < 900 else sla.eigsh(M, 1, which="SA", return_eigenvectors=False)[0]
        ref = mapped(ns, E, F, N, nh, th)[0]; cost = (eta[:len(E)]**2).sum()+K/2*(eta[len(E):]**2).sum()
        worst = min(worst, lo-(e0+ref)/2+cost/2); raw = min(raw, lo-ref)
check("B2 every choice of paths: E(theta,eta) >= (E(0)+E(theta,0))/2 - (1/2)(t sum eta_l^2 + (K/2) sum eta_p^2)", worst > -1e-9, f"smallest margin {worst:.4f}")
ns, E, F = graph((2, 2, 2)); up_, dn_, viol, mar = 0, 0, 9, 9; allpat = [q for q in itertools.product((0, 1), repeat=4) if q[0] == 0]
for rep in range(14):
    f = rng.choice([.3, 1, 2]); th = rng.uniform(-1, 1, len(E))*f; ch = {}
    for q in (allpat if rep % 2 else [(0, 0, 0, 0)]): kk = int(rng.integers(-1, 2)) if rep % 2 else 1; ch[q] = kk; ch[tuple(1-x for x in q)] = -kk
    KK = [.7, 6.][rep//2 % 2]; gs = lambda M: sla.eigsh(M, 1, which="SA", return_eigenvectors=False)[0]
    lo = gs(patterns(ns, E, F, 2, 4, th, K=KK, choice=ch)); ref = gs(patterns(ns, E, F, 2, 4, th, K=KK)); e0 = low(bosons(ns, E, np.ones(len(E)), 4)); e2 = low(bosons(ns, E, np.exp(2j*th), 4))
    fl = [sum(s*th[l] for l, s in p) for p in F]; up_ = max(up_, lo-ref); dn_ = min(dn_, lo-ref); viol = min(viol, lo-e0-(e2-e0)/4); mar = min(mar, lo-(e0+ref)/2+KK/4*sum((abs(x)+0)**2 for x in fl))
check("B2b cube, 4 holes, bond electrons of a face on other paths (round the face): the bound with the square of the fluxes holds", mar > -1e-9, f"{mar:.4f}")
check("    control: the choice of the path is a real choice, it changes the lowest energy", max(up_, -dn_) > 1e-3, f"change {dn_:.4f} to {up_:.4f}; E-E(0)-(E(2A)-E(0))/4 down to {viol:.4f}")
# N-fold field
for name, (ns, E, _), nh in (("cube", graph((2, 2, 2)), 2), ("cube", graph((2, 2, 2)), 4), ("torus 3x3x3", torus(3, 3), 2)):
    e0 = low(bosons(ns, E, np.ones(len(E)), nh)); f0 = low(bosons(ns, E, np.ones(len(E)), nh, True))
    for N in (2, 4, 6):
        m = 9; mf = 9; mb = 9
        for rep in range(40 if ns == 8 else 8):
            th = rng.uniform(-1, 1, len(E))*rng.choice([.05, .4, 3]); u = 2*np.pi/N*rng.integers(0, N, len(E))*(rng.random(len(E)) < rng.choice([0, .2, 1]))
            eN = low(bosons(ns, E, np.exp(1j*N*th), nh))-e0; m = min(m, low(bosons(ns, E, np.exp(1j*(th+u)), nh))-e0-eN/N**2)
            mf = min(mf, low(bosons(ns, E, np.exp(1j*(th+u)), nh, True))-f0)
            v = u+1.3*(rng.random(len(E)) < .5); mb = min(mb, low(bosons(ns, E, np.exp(1j*(v-v)), nh))-e0-(low(bosons(ns, E, np.exp(1j*N*(v-u+th)), nh))-e0)/N**2)
        check(f"B3 {name}, {nh} holes, N={N}: E(u,A)-E(0) >= N^-2 [E(0,NA)-E(0)], random u in Z_N and A", m > -1e-9, f"smallest {m:.1e}")
        if nh == 4 or ns == 27: check("   controls: fermionic holes gain from a field; a field that is not in Z_N is not free", mf < -1e-3 and mb < -1e-3, f"{mf:.3f} {mb:.4f}")
ns, E, _ = torus(3, 2); cut = np.array([j == 0 and k//3 == 2 for k in range(9) for j in range(2)])
tw = lambda phi, s: low(bosons(ns, E, np.exp(1j*phi*cut)*np.where(cut, s, 1), 4))
p = [min(tw(x, 1), tw(x, -1)) for x in (.3, .3+np.pi, np.pi)]; check("B4 period h/2e of the lowest energy; control: bond electrons locked (u=1): only h/e", abs(p[0]-p[1]) < 1e-10 and tw(np.pi, 1)-tw(0, 1) > .05, f"{abs(p[0]-p[1]):.1e}, locked {tw(np.pi,1)-tw(0,1):.3f}")
# ---------------------------------------------------------------- true electrons on one square: 4 sites, 8 bond orbitals, 24 spin orbitals
def cre(n):
    Z, C, I = np.diag([1., -1]), np.array([[0, 0], [1., 0]]), np.eye(2); out = []
    for k in range(n):
        M = np.eye(1)
        for q in range(n): M = np.kron(C if q == k else Z if q < k else I, M)   # mode q = bit q
        out.append(sp.csr_matrix(M))
    return out
c = cre(6); vac = np.zeros(64); vac[0] = 1          # at every vertex: orbitals 0: site, 1: bond that arrives (head), 2: bond that leaves (tail)
def sing(A):
    if not A: return vac
    x, y = sorted(A); return ((c[2*x]@c[2*y+1]-c[2*x+1]@c[2*y])@vac)/math.sqrt(2)
sets = [frozenset(), frozenset((0, 1)), frozenset((0, 2)), frozenset((1, 2))]; Ev = lambda A2, A: np.outer(sing(A2), sing(A))
Pv = sum(Ev(A, A) for A in sets); occ = np.array([[(s >> 2*o & 1)+(s >> 2*o+1 & 1) for s in range(64)] for o in range(3)])
up = np.array([sum(s >> 2*o & 1 for o in range(3)) for s in range(64)]); dn = np.array([sum(s >> 2*o+1 & 1 for o in range(3)) for s in range(64)])
def electrons(seg, corner=False, J=12., U=12., K=.7, nup=3, ndn=3):   # seg[l] = integrals of A over the three thirds of bond l=(l,l+1)
    pairs = [(a, b) for a in range(64) for b in range(64) if up[a]+up[b] <= nup and dn[a]+dn[b] <= ndn]; by = {}
    for a, b in pairs: by.setdefault((up[a]+up[b], dn[a]+dn[b]), []).append(a+64*b)
    keys = np.sort(np.concatenate([np.add.outer(np.array(x), 4096*np.array(by[nup-q[0], ndn-q[1]])).ravel() for q, x in by.items() if (nup-q[0], ndn-q[1]) in by]))
    loc = [keys >> 6*v & 63 for v in range(4)]; R, C, D = [], [], []
    diag = np.zeros(len(keys)); nl = [occ[2][loc[l]]+occ[1][loc[(l+1) % 4]] for l in range(4)]
    for l in range(4): diag += U*(nl[l]-1)**2+J
    def add(ops, val, cond=None):           # tensor product of local matrices {vertex: matrix} on the sector
        its = [[(v, r, q, M[r, q]) for r, q in zip(*np.nonzero(abs(M) > 1e-14))] for v, M in ops.items()]
        for combo in itertools.product(*its):
            sel = np.ones(len(keys), bool) if cond is None else cond.copy(); dk = 0; x = val
            for v, r, q, m in combo: sel &= loc[v] == q; dk += (int(r)-int(q)) << 6*v; x = x*m
            s = np.nonzero(sel)[0]
            if len(s): R.append(np.searchsorted(keys, keys[s]+dk)); C.append(s); D.append(np.full(len(s), x, complex))
    for v in range(4): add({v: Pv}, -J)
    for l in range(4):
        v, w = l, (l+1) % 4; site = np.exp(-1j*seg[l].sum())
        for A in sets:
            for B in sets:
                if 0 in A or 0 not in B or (2 in A) == (1 in B): continue
                ph = site*np.exp(1j*seg[l][1]*(1 if 2 in A else -1)); ops = {v: Ev(A ^ {0, 2}, A), w: Ev(B ^ {0, 1}, B)}
                add(ops, -ph); add({x: M.T for x, M in ops.items()}, -np.conj(ph))
    Phi = seg.sum()
    for sig in itertools.product((0, 1), repeat=4):   # sig[l]=1: electron of bond l at its head
        for holes in [None]:
            Av = [frozenset([1]*sig[v-1]+[2]*(1-sig[v])) for v in range(4)]; Av = [A if len(A) % 2 == 0 else A | {0} for A in Av]
            ph = sum(seg[l][1]*(1-2*sig[l]) for l in range(4)); ph += (-Phi if sum(sig) == 0 else Phi if sum(sig) == 4 else 0) if corner else 0
            add({v: Ev(Av[v] ^ {1, 2}, Av[v]) for v in range(4)}, -K/2*np.exp(1j*ph)); add({v: Ev(Av[v], Av[v]) for v in range(4)}, K/2)
    n = len(keys); H = sp.csr_matrix((np.concatenate(D), (np.concatenate(R), np.concatenate(C))), shape=(n, n))+sp.diags(diag)
    return H
sq = (4, [(0, 1), (1, 2), (2, 3), (3, 0)]); ring = [[(l, 1) for l in range(4)]]
for rep in range(3):
    seg = rng.normal(size=(4, 3))*[.3, .8, 2][rep]; H = electrons(seg); herm = abs(H-H.conj().T).max()
    ev = np.sort(sla.eigsh(H, 10, which="SA", return_eigenvectors=False, tol=1e-11, ncv=60)); th = -seg.sum(1); m = mapped(*sq, ring, 2, 2, th)[:10]   # ncv = 20 missed a level once
    check(f"A{rep+1} true electrons (dimension {H.shape[0]}), A on every piece of every bond, flux {seg.sum():.3f}: 10 lowest levels = bosons in u and theta", herm < 1e-12 and abs(ev-m).max() < 1e-7, f"{abs(ev-m).max():.1e}")
    wr = np.sort(mapped(*sq, ring, 2, 2, th*0)[:10]); check("   control: without the field the levels are different", abs(wr-m).max() > 1e-3, f"{abs(wr-m).max():.3f}")
    Hc = electrons(seg, corner=True); ec = sla.eigsh(Hc, 1, which="SA", return_eigenvectors=False, tol=1e-10)[0]; e0 = mapped(*sq, ring, 2, 2, 0*th)[0]
    eta = abs((seg.sum()+np.pi) % (2*np.pi)-np.pi); print(f"       paths round the corners: lowest level {ec:.5f} instead of {ev[0]:.5f}, zero field {e0:.5f}")
    check("   still above the general bound", ec >= (e0+m[0])/2-.5*.35*eta**2-1e-9 and ec >= e0-1e-9)
print("all passed" if not bad else f"{bad} FAILED", f"peak {mem():.0f} MB, {time.time()-t0:.0f} s"); sys.exit(bad > 0)
