# The definitions of lean/Heat/Statement.lean typed again, line by line, for small instances, and compared with formulas (3) and (4) of the paper.
# Floating point; not used in any proof. Part A: one vertex, M = 1, all 9 orbitals. Part B: two vertices and their edge, M = 1, 8 orbitals, 65536 states.
# Part C: hop and face term as maps of sets of orbitals. Names as in the Lean file.
import itertools, math, random, sys, resource
import numpy as np, scipy.sparse as sp
from scipy.sparse.csgraph import connected_components
bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ") + text, flush=True)
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    if m > 280: print("FAIL memory"); sys.exit(1)
    return m
F, T = False, True                                        # Bool; spin: T = up
def slots(M): return [s for i in range(M) for s in (("orb", F, i), ("orb", T, i))] + [("fwd", 0), ("fwd", 1), ("fwd", 2), ("bwd", 0), ("bwd", 1), ("bwd", 2), ("idle",)]
def evens(sl): return [frozenset(c) for k in range(0, len(sl)+1, 2) for c in itertools.combinations(sl, k)]
r2 = 1/math.sqrt(2)

# ---------- Part A: vectors as dictionaries {occupation number string: amplitude}
SL = slots(1); idx = {(s, u): 2*i+(0 if u else 1) for i, s in enumerate(SL) for u in (T, F)}
def sg(b, m): return -1 if bin(b & ((1 << m)-1)).count("1") % 2 else 1
def c(k, x):                                              # annihilator
    m = idx[k]; return {b ^ (1 << m): a*sg(b, m) for b, a in x.items() if b >> m & 1}
def cs(k, x):                                             # its adjoint
    m = idx[k]; return {b | (1 << m): a*sg(b, m) for b, a in x.items() if not b >> m & 1}
def lin(*t):
    o = {}
    for z, x in t:
        for b, a in x.items(): o[b] = o.get(b, 0)+z*a
    return {b: a for b, a in o.items() if abs(a) > 1e-14}
def singlet(a, b, x, sign=-1): return lin((r2, cs((a, T), cs((b, F), x))), (sign*r2, cs((a, F), cs((b, T), x))))
def cluster(A, x, sign=-1):
    l = [s for s in SL if s in A]
    for k in range(len(l)-2, -1, -2): x = singlet(l[k], l[k+1], x, sign)
    return x
def pairOp(x, sign=-1):
    one, onep = ("orb", F, 0), ("orb", T, 0)
    return lin((r2, c((onep, F), c((one, T), x))), (sign*r2, c((onep, T), c((one, F), x))))
def spinminus(x): return lin(*[(1, cs((s, F), c((s, T), x))) for s in SL])
def spinplus(x): return lin(*[(1, cs((s, T), c((s, F), x))) for s in SL])
def dist(x, y): return max([abs(v) for v in lin((1, x), (-1, y)).values()] or [0])
def partA(sign):
    vac = {0: 1.}; e = [0.]*5; Q = {("orb", F, 0), ("orb", T, 0)}
    for A in evens(SL):
        s = cluster(A, vac, sign); e[0] = max(e[0], abs(sum(a*a for a in s.values())-1))
        for b in s: e[1] = max(e[1], max(abs((b >> idx[(q, T)] & 1)+(b >> idx[(q, F)] & 1)-(q in A)) for q in SL))
        e[2] = max([e[2]]+[abs(a) for a in spinminus(s).values()]+[abs(a) for a in spinplus(s).values()])
        rest = cluster(A-Q, vac, sign) if Q <= A else {}
        e[3] = max(e[3], dist(pairOp(s), rest))
        if Q <= A: e[4] = max(e[4], dist(singlet(("orb", F, 0), ("orb", T, 0), rest), s))
    return e
e = partA(-1)
say(max(e) < 1e-12, f"A: 256 even sets: s_A has norm 1, one electron on each orbital of A, spin 0; q s_A = s_(A minus 1,1') if 1,1' are in A, otherwise 0; s_A = Q* s_(A minus 1,1'): largest error {max(e):.1e}")
e = partA(+1); say(e[2] > .5 and e[3] > .5, f"control, must fail: plus instead of minus in `singlet`: spin 0 is wrong by {e[2]:.2f}, the action of q by {e[3]:.2f}")

# ---------- Part B: two vertices v, w = v + e_0; of the orbitals only 1, 1', the two ends of the edge, idle
KEEP = {0: [("orb", F, 0), ("orb", T, 0), ("fwd", 0), ("idle",)], 1: [("orb", F, 0), ("orb", T, 0), ("bwd", 0), ("idle",)]}
modes = [(v, s, u) for v in (0, 1) for s in KEEP[v] for u in (T, F)]; n = len(modes); N = 2**n; B0 = np.arange(N)
def par(b):
    b = b.copy()
    for k in (8, 4, 2, 1): b ^= b >> k
    return 1-2*(b & 1)
cm = {}
for m, k in enumerate(modes):
    b = B0[(B0 >> m & 1) == 1]; cm[k] = sp.csr_matrix((par(b & ((1 << m)-1)).astype(float), (b ^ (1 << m), b)), shape=(N, N))
I = sp.identity(N, format="csr"); st = lambda X: X.T.tocsr()
def Singlet(v, a, b): return r2*(st(cm[v, a, T]) @ st(cm[v, b, F])-st(cm[v, a, F]) @ st(cm[v, b, T]))
def Cluster(v, A):
    X = I; l = [s for s in KEEP[v] if s in A]
    for k in range(len(l)-2, -1, -2): X = Singlet(v, l[k], l[k+1]) @ X
    return X
def occ(k): return st(cm[k]) @ cm[k]
def Vacant(v):
    X = I
    for s in KEEP[v]: X = X @ (I-occ((v, s, T))) @ (I-occ((v, s, F)))
    return X
E = {}
for v in (0, 1):
    V = Vacant(v); C = {A: Cluster(v, A) for A in evens(KEEP[v])}
    for A1 in C:
        for A in C: X = C[A1] @ V @ st(C[A]); X.eliminate_zeros(); E[v, A1, A] = X
Ev = [evens(KEEP[0]), evens(KEEP[1])]; good = [sum(E[v, A, A] for A in Ev[v]) for v in (0, 1)]
move = sp.csr_matrix((N, N))
for f in (F, T):
    for A in Ev[0]:
        for B in Ev[1]:
            if ("orb", f, 0) not in A and ("orb", f, 0) in B and ((("fwd", 0) in A) == (("bwd", 0) not in B)):
                move = move+E[0, A ^ {("orb", f, 0), ("fwd", 0)}, A] @ E[1, B ^ {("orb", f, 0), ("bwd", 0)}, B]
def q(v, sign=-1): return r2*(cm[v, ("orb", T, 0), F] @ cm[v, ("orb", F, 0), T]+sign*cm[v, ("orb", T, 0), T] @ cm[v, ("orb", F, 0), F])
def ham(J, t, back=1.): return (J*(2*I-good[0]-good[1])-t*(move+back*st(move))).tocsr()
def thermal(h, beta, ops):                                # Tr e^(-beta h) and Tr e^(-beta h) A over all states, by blocks
    g = h.copy(); g.data[abs(g.data) < 1e-13] = 0; g.eliminate_zeros()
    k, lab = connected_components(g, directed=False); order = np.argsort(lab, kind="stable"); ends = np.r_[0, np.cumsum(np.bincount(lab))]
    inv = np.empty(N, int); inv[order] = np.arange(N); G = g[order][:, order].tocsr(); O = [o[order][:, order].tocsr() for o in ops]; Z = 0; R = np.zeros(len(ops)); big = 0
    d = G.diagonal(); D = [o.diagonal() for o in O]; size = np.diff(ends); one = ends[:-1][size == 1]; w = np.exp(-beta*d[one]); Z += w.sum()
    for i in range(len(ops)): R[i] += (w*D[i][one]).sum()
    for a, s in zip(ends[:-1][size > 1], size[size > 1]):
        H = G[a:a+s, a:a+s].toarray(); w, U = np.linalg.eigh(H); X = (U*np.exp(-beta*w)) @ U.T; Z += np.trace(X); big = max(big, s)
        for i, o in enumerate(O): R[i] += np.sum(X*o[a:a+s, a:a+s].toarray().T)
    return Z, R/Z, big
def paper(J, t, beta):                                    # formulas (3), (4) for two vertices, one edge, M = 1
    sx = np.array([[0, .5], [.5, 0]]); sy = np.array([[0, -.5j], [.5j, 0]]); X = (np.kron(sx, sx)+np.kron(sy, sy)).real; S = np.kron(sx, sx); lam = 2*t; D = 4**4-2**3; Z = GG = 0
    w, U = np.linalg.eigh(X)
    for cc, p in ((0, .5), (1, .25), (-1, .25)):
        x = (U*np.exp(beta*lam*cc*w)) @ U.T; z = np.trace(x); Z += 4*p*z*z; GG += 4*p*np.trace(x @ S)**2
    Z += 2*D*math.exp(-beta*J)*2*4+(D*math.exp(-beta*J))**2; return Z, 4*GG/Z
err = 0; out = []
for J, t, beta in ((1.3, .7, .9), (40., 1., .4), (.2, 1.5, 2.)):
    h = ham(J, t); O = [st(q(0)) @ q(1), st(q(1)) @ q(0), st(q(0)) @ q(0)]; Z, R, big = thermal(h, beta, O); Zp, Gp = paper(J, t, beta); out.append((Z, R[0], R[2]))
    err = max(err, abs(Z/Zp-1), abs(R[0]/Gp-1), abs(R[1]/Gp-1), abs(h-st(h)).max()); mem()
say(err < 1e-10, f"B: trace over all 65536 states and <q_x* q_y>, both orders, from the formal definitions = formulas (3), (4), three cases: largest relative error {err:.1e}; <q_x* q_y> = {out[0][1]:.6f}, {out[1][1]:.6f}, {out[2][1]:.6f}; blocks up to {big}")
P = good[0]; cnt = P.diagonal().sum()/4**4
say(abs(P @ P-P).max() < 1e-12 and abs(P-st(P)).max() < 1e-12 and abs(cnt-8) < 1e-9, f"B: P_v is an orthogonal projection of rank {cnt:.0f} = 2^3 of 4^4 on its vertex (2^(2M+6) of 4^(2M+7) for the whole vertex)")
num = lambda v, L: sum(occ((v, s, u)) for s in L for u in (T, F))
NE = num(0, [("fwd", 0)])+num(1, [("bwd", 0)]); NS = num(0, KEEP[0][:2])+num(1, KEEP[1][:2]); com = lambda X, Y: abs(X @ Y-Y @ X).max()
x = [com(move, NE), com(move, NS), com(move, num(0, KEEP[0]))]
say(max(x[:2]) < 1e-12 and x[2] > .1, f"B: a hop keeps the number of electrons on the edge and on the site orbitals (commutators {x[0]:.0e}, {x[1]:.0e}) and changes the number of a vertex (commutator {x[2]:.2f})")
h = ham(1.3, .7); Z0, R0, _ = thermal(h, .9, [st(q(0)) @ q(1)]); _, Rm, _ = thermal(ham(1.3, -.7), .9, [st(q(0)) @ q(1)])
say(abs(Rm[0]/R0[0]-1) < 1e-10, "B: t -> -t changes nothing (the sign of an edge is summed over)")
_, R1, _ = thermal(h, .9, [st(q(0, 1)) @ q(1, 1)]); say(abs(R1[0]) < 1e-12 < R0[0], f"control, must fail: plus instead of minus in `pairOp`: the correlation is {R1[0]:.1e} instead of {R0[0]:.6f}")
h1 = ham(1.3, .7, 0.); x = [abs(h-st(h)).max(), abs(h1-st(h1)).max()]; say(x[0] < 1e-12 and x[1] > .1, f"control, must fail: hops in one direction only: the Hamiltonian is not self-adjoint, largest entry of the difference {x[1]:.2f} (both directions: {x[0]:.0e})")
Z2, R2, _ = thermal(ham(1.3, .7), .9, [st(q(0)) @ q(1)]); Zn, Gn = paper(1.3, .35, .9); say(abs(R2[0]/Gn-1) > .1, f"control, must fail: lambda = t instead of 2t in the paper's formula: {Gn:.6f} instead of {R2[0]:.6f}")

# ---------- Part C: sets of orbitals, M = 5 for hops; the four corners of a face
rng = random.Random(3); SL5 = slots(5); ok = True; nhop = 0
def rs(): A = {s for s in SL5 if rng.random() < .5}; return frozenset(A if len(A) % 2 == 0 else A ^ {("idle",)})
def moves(A, B, j): return [(A ^ {("orb", f, i), ("fwd", j)}, B ^ {("orb", f, k), ("bwd", j)}) for f in (F, T) for i in range(5) for k in range(5) if ("orb", f, i) not in A and ("orb", f, k) in B and ((("fwd", j) in A) == (("bwd", j) not in B))]
site = lambda A, f: sum(s[0] == "orb" and s[1] == f for s in A)
for _ in range(3000):
    A, B = rs(), rs(); j = rng.randrange(3); L = moves(A, B, j); one = (("fwd", j) in A) != (("bwd", j) in B); nhop += len(L)
    ok &= len(L) == (sum((5-site(A, f))*site(B, f) for f in (F, T)) if one else 0)
    for A1, B1 in L:
        df = [site(A1, f)-site(A, f) for f in (F, T)]
        ok &= len(A1) % 2 == 0 == len(B1) % 2 and sorted(df) == [0, 1] and [site(B, f)-site(B1, f) for f in (F, T)] == df and (("fwd", j) in A1) == (("bwd", j) in B) and (("bwd", j) in B1) == (("fwd", j) in A) and len(A1)-len(A) in (0, 2) and (("idle",) in A1) == (("idle",) in A)
say(ok and nhop > 10000, f"C: {nhop} hops, M = 5: even sets stay even, one site electron goes from w to v in its group, the edge electron changes its end, a vertex gains 0 or 2 electrons; number of terms as in S+ S-")
def face(i, j, wrong=False):                              # [(corner, its two orbitals)], [edges: (corner, orbital), (corner, orbital)] exactly as in `turn`
    fl = [{("fwd", i), ("fwd", j)}, {("bwd", i), ("bwd", j) if wrong else ("fwd", j)}, {("bwd", i), ("bwd", j)}, {("fwd", i), ("bwd", j)}]
    return fl, [((0, ("fwd", i)), (1, ("bwd", i))), ((1, ("fwd", j)), (2, ("bwd", j))), ((3, ("fwd", i)), (2, ("bwd", i))), ((0, ("fwd", j)), (3, ("bwd", j)))]
def turn(X, i, j, wrong=False):
    fl, ed = face(i, j, wrong)
    return tuple(X[k] ^ fl[k] for k in range(4)) if all((a[1] in X[a[0]]) != (b[1] in X[b[0]]) for a, b in ed) else None
def testC(wrong):
    ok = True; hit = 0
    for _ in range(20000):
        i, j = sorted(rng.sample(range(3), 2)); X = [rs() for _ in range(4)]; fl, ed = face(i, j)
        for a, b in ed:                                   # one electron on most edges
            if rng.random() < .9 and (a[1] in X[a[0]]) == (b[1] in X[b[0]]): X[b[0]] = X[b[0]] ^ {b[1], ("idle",)}
        X = tuple(X); Y = turn(X, i, j, wrong)
        if Y is None: continue
        hit += 1; ok &= all((a[1] in Y[a[0]]) == (b[1] in X[b[0]]) and (b[1] in Y[b[0]]) == (a[1] in X[a[0]]) for a, b in ed) and turn(Y, i, j, wrong) == X
        ok &= all(Y[k]-{s for e in ed for a in e if a[0] == k for s in [a[1]]} == X[k]-{s for e in ed for a in e if a[0] == k for s in [a[1]]} for k in range(4))
        if not wrong:                                     # the face term commutes with the hop on its first edge
            one = sorted((sorted(map(str, turn((a, b)+X[2:], i, j)[0])), sorted(map(str, turn((a, b)+X[2:], i, j)[1]))) for a, b in moves(X[0], X[1], i)); two = sorted((sorted(map(str, a)), sorted(map(str, b))) for a, b in moves(Y[0], Y[1], i)); ok &= one == two
    return ok, hit
ok, hit = testC(False); say(ok and hit > 3000, f"C: face term on {hit} configurations: each of the four edge electrons changes its end, nothing else moves, its square is 1, it commutes with a hop on the face")
ok, hit = testC(True); say(not ok, "control, must fail: one wrong orbital at the second corner of the face")
print(f"peak {mem():.0f} MB"); print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
