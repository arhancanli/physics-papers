#!/usr/bin/env python3
"""Theorem 3 (infrared bound) on the cube 2 x 2 x 2 with M = 2, for every field h: floating point check, not used in the proof. About two minutes.
Two spins 1/2 of a group at a vertex have total spin 1 or 0. All 3^12 bond fields c, by classes up to gauge and symmetry; all 2^8 sets of broken vertices;
four temperatures; frequencies 0 and 2 pi T; K >= 0. lambda = 1, t = 1/2. Each connected signed graph of spins 1 is diagonalized exactly."""
import itertools, resource, sys, time, numpy as np
T0 = time.time(); bad = 0
def say(ok, text):
    global bad; bad += not ok; print(("PASS " if ok else "FAIL ") + text, flush=True)
BET = [0.2, 0.6, 1.5, 4.0]; KK = [0, 1]            # beta*lambda and frequency number (omega = 2 pi k T)
V = list(itertools.product((0, 1), repeat=3)); ID = {v: i for i, v in enumerate(V)}
E = [(ID[v], ID[tuple(v[j] ^ (j == d) for j in range(3))]) for v in V for d in range(3) if v[d] == 0]
EI = {e: i for i, e in enumerate(E)}; EI.update({(b, a): i for (a, b), i in list(EI.items())})
F = [[EI[(ID[a], ID[b])] for a, b in itertools.combinations([v for v in V if v[d] == s], 2) if sum(x != y for x, y in zip(a, b)) == 1] for d in range(3) for s in (0, 1)]
AUT = [[ID[tuple(v[p[j]] ^ f[j] for j in range(3))] for v in V] for p in itertools.permutations(range(3)) for f in itertools.product((0, 1), repeat=3)]
AUTE = [[EI[(a[x], a[y])] for x, y in E] for a in AUT]      # edge i goes to AUTE[i]
def gaugefix(c):
    "tree edges +1 (breadth first from the lowest vertex of every component)"
    s = [0]*8
    for r in range(8):
        if s[r]: continue
        s[r] = 1; st = [r]
        while st:
            x = st.pop(0)
            for i, (a, b) in enumerate(E):
                if c[i] and x in (a, b):
                    y = a + b - x
                    if not s[y]: s[y] = s[x]*c[i]; st.append(y)
    return tuple(c[i]*s[a]*s[b] for i, (a, b) in enumerate(E))
memo = {}
def canon(c):
    if c in memo: return memo[c]
    g = gaugefix(c)
    if g in memo: memo[c] = memo[g]; return memo[g]
    best = None
    for k in range(48):
        d = [0]*12
        for i in range(12): d[AUTE[k][i]] = g[i]
        d = gaugefix(tuple(d))
        if best is None or d > best[0]: best = (d, k)
    memo[g] = memo[c] = best; return best
def solve(c):
    "one connected signed graph of spins 1: returns vertices, Z, S_eq, D for every beta and frequency (log scale by the lowest level)"
    vs = sorted({x for i in range(12) if c[i] for x in E[i]}) or [0]
    n = len(vs); pos = {v: j for j, v in enumerate(vs)}
    st = np.array(list(itertools.product((1, 0, -1), repeat=n)), dtype=np.int8); tot = st.sum(1)
    code = (st + 1) @ (3**np.arange(n)[::-1])
    sec = {m: np.where(tot == m)[0] for m in range(n + 1)}; loc = np.zeros(3**n, int); inv = np.zeros(3**n, int); inv[code] = np.arange(3**n)
    for m in sec: loc[sec[m]] = np.arange(len(sec[m]))
    p3 = 3**np.arange(n)[::-1]
    def sector(m):
        idx = sec[m]; H = np.zeros((len(idx), len(idx)))
        for i in range(12):
            if c[i]:
                a, b = pos[E[i][0]], pos[E[i][1]]
                ok = np.where((st[idx, a] < 1) & (st[idx, b] > -1))[0]; new = inv[code[idx[ok]] + p3[a] - p3[b]]
                H[loc[new], ok] -= c[i]*1.0            # -c (S+S- + h.c.)/2, each matrix element sqrt2*sqrt2 = 2
        H = H + H.T; return np.linalg.eigh(H)
    # weights are taken relative to the lowest level, which lies in the sector m = 0
    w, u = sector(0); E0 = w[0]; Z = {b: np.exp(-b*(w - E0)).sum() for b in BET}
    D = {(b, k): np.zeros((n, n)) for b in BET for k in KK}; Q = {b: np.zeros((n, n)) for b in BET}
    for m in range(n):
        w1, u1 = sector(m + 1)
        for b in BET: Z[b] += 2*np.exp(-b*(w1 - E0)).sum()
        rows = []
        for x in range(n):
            ok = np.where(st[sec[m], x] < 1)[0]; rows.append((loc[inv[code[sec[m][ok]] + p3[x]]], ok))
        for c0 in range(0, len(w1), 250):                    # blocks of upper levels, to save memory
            bl = slice(c0, c0 + 250); wb = w1[bl]; A = np.empty((n, len(wb), len(w)))
            for x, (new, ok) in enumerate(rows): A[x] = np.sqrt(2)*(u1[new, bl].T @ u[ok])
            d = w[None, :] - wb[:, None]                     # E_n - E_m with m the upper index
            for b in BET:
                e1, e0 = np.exp(-b*(wb - E0))[:, None], np.exp(-b*(w - E0))[None, :]
                small = abs(d) < 1e-9
                base = np.where(small, b*(e1 + e0)/2, (e1 - e0)/np.where(small, 1, d))
                for k in KK:
                    om = 2*np.pi*k/b; ker = base*(d*d/(d*d + om*om) if k else 1.0)
                    for x in range(n): D[b, k][x] += A.reshape(n, -1) @ (A[x]*ker).ravel()   # factor 2: sectors m and -m-1
                ker = (e1 + e0)/2
                for x in range(n): Q[b][x] += A.reshape(n, -1) @ (A[x]*ker).ravel()
            del A
        w, u = w1, u1
    full = lambda M: (lambda R: (R.__setitem__(np.ix_(vs, vs), M), R)[1])(np.zeros((8, 8)))
    return vs, {b: (np.log(Z[b]) - b*E0) for b in BET}, {b: full(Q[b])/Z[b] for b in BET}, {q: full(D[q])/Z[q[0]] for q in D}
def comps(c, S):
    "components with at least two vertices of the graph c induced on the vertex set S (bit mask)"
    c = [c[i] if (S >> E[i][0]) & 1 and (S >> E[i][1]) & 1 else 0 for i in range(12)]; seen = set(); out = []
    for i in range(12):
        if c[i] and i not in seen:
            ve = set(E[i]); es = {i}; grow = True
            while grow:
                grow = False
                for j in range(12):
                    if c[j] and j not in es and (E[j][0] in ve or E[j][1] in ve): es.add(j); ve |= set(E[j]); grow = True
            seen |= es; out.append((tuple(c[j] if j in es else 0 for j in range(12)), ve))
    return out
cls = {}
for c in itertools.product((0, 1, -1), repeat=12):
    g = gaugefix(c); cls[g] = cls.get(g, 0) + 1
rep = {}
for g, m in cls.items():
    r = canon(g)[0]; rep[r] = rep.get(r, 0) + m
del cls
conn = {canon(cc)[0] for r in rep for S in range(256) for cc, ve in comps(r, S)}
say(sum(rep.values()) == 3**12, f"{len(rep)} classes of bond fields, together 3^12; {len(conn)} connected signed graphs")
C = {c: solve(c) for c in sorted(conn, key=sum)}
nb = len(BET); bits = np.array([[(S >> x) & 1 for x in range(8)] for S in range(256)]); nbr = 8 - bits.sum(1)
ZE = [0.0, 4.0, 16.0]; K0 = [0.0, 0.5, 2.0, -4.0]
acc = {}
B = np.zeros((12, 8)); 
for i, (a, b) in enumerate(E): B[i, a] = 1; B[i, b] = -1
adj = np.zeros((16, 16)); 
for a, b in E: adj[np.ix_([2*a, 2*a+1], [2*b, 2*b+1])] = 1
adj += adj.T; w, u = np.linalg.eigh(adj); bt = BET[0]*0.5
line = sum(0.5**k*(u*np.exp(k*bt*w)) @ u.T for k in range(1, 400)); worst_line = 0
for r, nr in rep.items():
    pr = nr*0.5**12*0.5**sum(map(abs, r)); cr = np.array(r)
    lz = np.zeros((256, nb)); D = np.zeros((256, nb, 2, 8, 8)); Q = np.zeros((256, nb, 8, 8))
    for S in range(256):
        cov = 0
        for cc, ve in comps(r, S):
            d, k = canon(cc); vs, L, q, DD = C[d]; a = AUT[k]; s = [0]*8; v0 = min(ve); s[v0] = 1; st = [v0]   # gauge: cc_l s_x s_y = d_{a(l)}
            while st:
                x = st.pop()
                for i, (p, o) in enumerate(E):
                    if cc[i] and x in (p, o):
                        y = p + o - x
                        if not s[y]: s[y] = s[x]*cc[i]*d[EI[(a[p], a[o])]]; st.append(y)
            sg = np.outer(s, s); ix = np.ix_(a, a)
            for j, bb in enumerate(BET):
                lz[S, j] += L[bb]; Q[S, j] += sg*q[bb][ix]
                for kk in KK: D[S, j, kk] += sg*DD[bb, kk][ix]
            cov |= sum(1 << v for v in ve)
        for x in range(8):
            if (S >> x) & 1 and not (cov >> x) & 1:
                lz[S] += np.log(3); Q[S, :, x, x] = 2/3; D[S, :, 0, x, x] = np.array(BET)*2/3
    Z = np.exp(lz); D *= Z[:, :, None, None, None]; Q *= Z[:, :, None, None]
    for x in range(8):                                     # sum over the spin sectors (1 or 0) of the good vertices
        hi = np.where(bits[:, x] == 1)[0]; lo = hi ^ (1 << x)
        Z[hi] += Z[lo]; D[hi] += D[lo]; Q[hi] += Q[lo]
    D /= Z[:, :, None, None, None]; Q /= Z[:, :, None, None]
    off = ~np.eye(8, dtype=bool); g1 = Q[255, 0]/2         # <s+ s-> of two orbitals = 2 G/M^2
    worst_line = max(worst_line, (abs(g1)/line[::2, ::2])[off].max())
    face = sum(np.prod(bits[:, sorted({v for i in f for v in E[i]})], axis=1)*np.prod(cr[f]) for f in F)
    eq = np.array([[Q[:, j, a, b] for a, b in E] for j in range(nb)])           # beta, edge, g
    for j in range(nb):
        for zi, z in enumerate(ZE):
            wz = pr*(np.where(nbr == 0, 1.0, 0.0) if z == 0 else z**nbr)*Z[:, j]**2
            for ki, k0 in enumerate(K0):
                W = wz*np.exp(k0*face); tot = W.sum(); A = acc.setdefault((j, zi, ki), dict(W=0, p0=0, M={}, cD=np.zeros(2), zP={}, e=0, gam=0, Gb=np.zeros(2)))
                A["W"] += tot; A["p0"] += tot*np.mean(cr == 0); A["e"] += np.mean([cr[i]*(W @ eq[j, i]) for i in range(12)]); A["gam"] += np.mean([W @ Q[:, j, x, x] for x in range(8)])
                for kk in KK:
                    A["cD"][kk] += np.mean([cr[i]*(W @ D[:, j, kk, a, b]) for i, (a, b) in enumerate(E)]); A["Gb"][kk] += np.mean([W @ D[:, j, kk, x, x] for x in range(8)])/BET[j]
                for p in ((0, 0), (0, 1), (1, 1)):
                    X = D[:, j, p[0]]*D[:, j, p[1]]; A["M"][p] = A["M"].get(p, 0) + np.tensordot(W, X, axes=(0, 0))
                    A["zP"][p] = A["zP"].get(p, 0) + np.mean([(cr[i] == 0)*(W @ X[:, a, b]) for i, (a, b) in enumerate(E)])
def solves(q):
    a, b = 0.0, q + 2
    for _ in range(200): m = (a + b)/2; a, b = (m, b) if m*np.tanh(m) < q else (a, m)
    return (a + b)/2
def phi(q, N): s = solves(q); return sum(q/(s*s + (np.pi*k)**2) for k in range(-N, N + 1))
best = {}; lo = 9; cases = 0
for (j, zi, ki), A in acc.items():
    W = A["W"]; p0 = A["p0"]/W; neg = K0[ki] < 0
    for p, M in A["M"].items():
        M = M/W; M = sum(M[np.ix_(a, a)] for a in AUT)/48; lhs = np.linalg.eigvalsh(B @ M @ B.T)[-1]; cases += not neg
        c1 = 1 + 2*p0; c2 = (A["cD"][p[0]] + A["cD"][p[1]])/W; c3 = A["zP"][p]/W
        for name, rhs in (("theorem", c1 + c2 - c3), ("first", c2 - c3), ("second", c1 - c3)):
            key = (name, neg); best[key] = max(best.get(key, 0), lhs/rhs if rhs > 0 else 99)
    e, gam = A["e"]/W, A["gam"]/W
    for N in (0, 1):
        G = (A["Gb"][0] + (2*A["Gb"][1] if N else 0))/W; lo = min(lo, G/(gam*phi(0.75*BET[j]*e/gam, N)), G/(e*phi(0.75*BET[j], N)))
say(best["theorem", False] <= 1, f"Theorem 3, M = 2, cube, every h, {cases} cases with K >= 0: largest left/right {best['theorem', False]:.4f}")
say(best["first", False] > 1, f"control, must fail: without the term (1 + 2 pi_0)/lambda^2: {best['first', False]:.3f}")
say(best["second", False] > 1, f"control, must fail: without the term with c_l: {best['second', False]:.3f}")
say(best["theorem", True] > 1, f"control, must fail: K = {2*K0[-1]:.0f} T: {best['theorem', True]:.3f}")
say(lo >= 1 - 1e-12, f"local bound (three edges per vertex instead of six), N = 0, 1: smallest left/right {lo:.8f}")
say(worst_line <= 1, f"line bound of Section 6 at beta t = {bt:.1f}: largest left/right {worst_line:.4f}")
pk = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10); say(pk < 280, f"peak {pk:.0f} MB, {time.time() - T0:.0f} s")
print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
