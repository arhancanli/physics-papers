# The infrared bound (Theorem 3) for EVERY field on the bonds, by exact diagonalization: ring of four (M = 1, 2, 5), cube of eight vertices (M = 1),
# all values c = 0, +1, -1 on all bonds, broken vertices, face term. Quotient = largest eigenvalue of R^(-1/2) L R^(-1/2); the theorem says <= 1. Floating point; not used in the proof.
import numpy as np, itertools, math, sys, resource
bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ") + text, flush=True)
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == "darwin" else 2**10)
    if m > 280: print("FAIL memory"); sys.exit(1)
    return m
def sectors(M): return [(M/2-k, math.comb(M, k)-(math.comb(M, k-1) if k else 0)) for k in range(M//2+1)]
class Graph:
    def __init__(s, nv, edges, faces, perms):
        s.nv, s.E, s.faces, s.perms = nv, edges, faces, perms; s.g = np.zeros((len(edges), nv))
        for l, (x, y) in enumerate(edges): s.g[l, x] += 1; s.g[l, y] -= 1
def ring(L): return Graph(L, [(x, (x+1) % L) for x in range(L)], [tuple(range(L))] if L == 4 else [], None)
def cube():
    V = list(itertools.product((0, 1), repeat=3)); ix = {v: i for i, v in enumerate(V)}; E = []; P = []
    for v in V:
        for a in range(3):
            if v[a] == 0: w = list(v); w[a] = 1; E.append((ix[v], ix[tuple(w)]))
    eix = {frozenset(e): i for i, e in enumerate(E)}; F = []
    for a, b in ((0, 1), (0, 2), (1, 2)):
        for z in (0, 1):
            q = [[0]*3 for _ in range(4)]
            for i, (r, t) in enumerate(((0, 0), (1, 0), (1, 1), (0, 1))): q[i][a] = r; q[i][b] = t; q[i][3-a-b] = z
            q = [ix[tuple(u)] for u in q]; F.append(tuple(eix[frozenset((q[i], q[(i+1) % 4]))] for i in range(4)))
    for p in itertools.permutations(range(3)):
        for f in V: P.append([ix[tuple(v[p[a]] ^ f[a] for a in range(3))] for v in V])
    return Graph(8, E, F, P)
def gauge(nv, E, c, on):                 # signs s_x such that c_l s_x s_y = 1 on a spanning forest
    s = [0]*nv; comp = 0
    for r in range(nv):
        if s[r]: continue
        s[r] = 1; comp += 1; st = [r]
        while st:
            x = st.pop()
            for l, (a, b) in enumerate(E):
                if c[l] and on[a] and on[b] and x in (a, b):
                    y = b if x == a else a
                    if not s[y]: s[y] = s[x]*c[l]; st.append(y)
    return s, comp
cacheE = {}
def solve(nv, E, c, S, betas, freqs, mu=0., e0=0.):
    # one group, spins S_x (0 = no spin); returns {beta: (Z, [G_omega (nv x nv)])}, hopping lam = 1, not normalized, energies counted from e0
    act = [x for x in range(nv) if S[x] > 0]; out = {}
    if not act: return {b: (math.exp(b*e0), [np.zeros((nv, nv)) for _ in freqs]) for b in betas}
    dims = [int(2*S[x]+1) for x in act]; conf = np.array(list(itertools.product(*[range(d) for d in dims]))); tot = conf.sum(1); N = len(conf)
    stride = np.array([math.prod(dims[i+1:]) for i in range(len(act))]); pos = {x: i for i, x in enumerate(act)}
    amp = [[0.]+[math.sqrt(S[x]*(S[x]+1)-(S[x]-k)*(S[x]-k+1)) for k in range(1, dims[i])] for i, x in enumerate(act)]   # S+ : k -> k-1
    sec = [np.where(tot == q)[0] for q in range(tot.max()+1)]; loc = np.zeros(N, int)
    for q in sec: loc[q] = np.arange(len(q))
    ev = []
    for q, idx in enumerate(sec):
        H = np.zeros((len(idx),)*2)
        for l, (a, b) in enumerate(E):
            if not c[l] or a not in pos or b not in pos: continue
            for a1, b1 in ((a, b), (b, a)):
                i, j = pos[a1], pos[b1]; ok = (conf[idx, i] > 0) & (conf[idx, j] < dims[j]-1); src = idx[ok]
                H[loc[src-stride[i]+stride[j]], loc[src]] -= .5*c[l]*np.array(amp[i])[conf[src, i]]*np.array(amp[j])[conf[src, j]+1]
        e, U = np.linalg.eigh(H); ev.append((e-mu*(sum(S)-q)-e0, U))
    O = []
    for q in range(1, len(sec)):
        idx = sec[q]; o = np.zeros((len(act), len(sec[q-1]), len(idx)))
        for i in range(len(act)):
            ok = conf[idx, i] > 0; src = idx[ok]; o[i][loc[src-stride[i]], loc[src]] = np.array(amp[i])[conf[src, i]]
        O.append(np.einsum("ab,iac,cd->ibd", ev[q-1][1], o, ev[q][1], optimize=True))
    for be in betas:
        Z = sum(np.exp(-be*e).sum() for e, _ in ev); G = []
        for n in freqs:
            om = 2*math.pi*n/be; g = np.zeros((nv, nv))
            for q in range(1, len(sec)):
                ea, eb = ev[q-1][0], ev[q][0]; D = eb[None, :]-ea[:, None]; pa, pb = np.exp(-be*ea)[:, None], np.exp(-be*eb)[None, :]
                small = abs(D) < 1e-9; Ds = np.where(small, 1., D); w = np.where(small, pa*(n == 0), (pa-pb)*Ds/(Ds**2+om**2)/be)
                g[np.ix_(act, act)] += .5*np.einsum("iab,jab,ab->ij", O[q-1], O[q-1], w, optimize=True)
            G.append(g)
        out[be] = (Z, G)
    return out
def run(gr, M, betas, kfs, bw, pairs, freqs, mu=0., lock=None, broken=True, pw=(.25, .25)):
    ne, nv = len(gr.E), gr.nv; acc = {(b, k): [0., np.zeros((len(pairs), nv, nv)), np.zeros((len(pairs), nv, nv)), np.zeros((len(pairs), nv, nv)), np.zeros((nv, nv))] for b in betas for k in kfs}
    secs = sectors(M); cl = []; e0 = -ne*{1: .5, 2: 1.5, 5: 7.0813}[M]-mu*nv*M/2      # fixed reference energy, against overflow
    if gr.perms:                         # classes of sets of bonds under the symmetries of the cube
        eix = {frozenset(e): i for i, e in enumerate(gr.E)}; ep = [[eix[frozenset((p[a], p[b]))] for a, b in gr.E] for p in gr.perms]; seen = {}
        for m in range(1 << ne):
            key = min(sum(1 << q[l] for l in range(ne) if m >> l & 1) for q in ep); seen[key] = seen.get(key, 0)+1
        cl = list(seen.items())
    else: cl = [(m, 1) for m in range(1 << ne)]
    cache = {}; count = 0
    for g in (itertools.product((1, 0), repeat=nv) if broken else [(1,)*nv]):
        for m, size in cl:
            on = [m >> l & 1 for l in range(ne)]; ones = [l for l in range(ne) if on[l]]
            for sg in itertools.product((1, -1), repeat=len(ones)):
                c = [0]*ne
                for l, e in zip(ones, sg): c[l] = e
                if lock:
                    if any(c[l] and c[l] != lock[l] for l in range(ne)): continue
                    w0 = .5**ne
                else:
                    s0, comp = gauge(nv, gr.E, c, [1]*nv)
                    if any(v != 1 for v in s0): continue        # one field of every gauge class of the vertices
                    w0 = .5**(ne-len(ones))*.25**len(ones)*2**(nv-comp)
                count += 1; res = {b: [0., [np.zeros((nv, nv)) for _ in freqs]] for b in betas}
                for S in itertools.product(secs, repeat=sum(g)):
                    it = iter(S); mult = 1; sp = []
                    for v in range(nv):
                        if g[v]: q = next(it); sp.append(q[0]); mult *= q[1]
                        else: sp.append(0.)
                    ce = [c[l] if sp[a] > 0 and sp[b] > 0 else 0 for l, (a, b) in enumerate(gr.E)]; s, _ = gauge(nv, gr.E, ce, [1]*nv)
                    cg = tuple(ce[l]*s[a]*s[b] for l, (a, b) in enumerate(gr.E)); key = (cg, tuple(sp))
                    if key not in cache: cache[key] = solve(nv, gr.E, cg, sp, betas, freqs, mu, e0)
                    for b in betas:
                        z, G = cache[key][b]; res[b][0] += mult*z
                        for i in range(len(freqs)): res[b][1][i] = res[b][1][i]+mult*G[i]*np.outer(s, s)
                for b in betas:
                    z, G = res[b]
                    for k in kfs:
                        w = size*w0*bw**(nv-sum(g))*math.exp(b/2*(k*sum(math.prod(c[l] for l in f)*all(g[v] for l in f for v in gr.E[l]) for f in gr.faces)-abs(k)*len(gr.faces)))
                        A = acc[b, k]; A[0] += w*z*z
                        for l, (x, y) in enumerate(gr.E): A[4][x, y] += w*z*z*(c[l] == 0)
                        for i, (p, q) in enumerate(pairs):
                            pp = G[p]*G[q]*b*b; A[1][i] += w*pp
                            for l, (x, y) in enumerate(gr.E): A[2][i][x, y] += w*c[l]*z*b*(G[p][x, y]+G[q][x, y]); A[3][i][x, y] += w*(c[l] == 0)*pp[x, y]
        mem()
    res = {}
    for (b, k), A in acc.items():
        Z = A[0]
        if gr.perms: A[1] = np.mean([A[1][:, p][:, :, p] for p in gr.perms], 0)
        for i in range(len(pairs)):
            L = gr.g @ (A[1][i]/Z) @ gr.g.T; t1, t2, t3 = [], [], []
            for x, y in gr.E: t1.append(1+2*A[4][x, y]/Z); t2.append(A[2][i][x, y]/Z); t3.append(A[3][i][x, y]/Z)
            t1, t2, t3 = map(np.array, (t1, t2, t3))
            if gr.perms: t1[:], t2[:], t3[:] = t1.mean(), t2.mean(), t3.mean()
            def q(R): return np.linalg.eigvalsh(L/np.sqrt(np.outer(R, R))).max() if R.min() > 0 else math.inf
            res[b, k, pairs[i]] = (q(t1+t2-t3), q(t2-t3+1e-12), q(.5*t1+t2-t3))
    return res, count
def line(name, r, cnt):
    k = max(r, key=lambda u: r[u][0]); w = max(r, key=lambda u: r[u][1])
    say(r[k][0] <= 1, f"{name}: {cnt} gauge classes, {len(r)} cases; largest quotient {r[k][0]:.3f} at T/lam = {1/k[0]:.2f}, K/lam = {k[1]}, frequencies {k[2]}")
    return r[w][1], max(v[2] for v in r.values())
if __name__ == "__main__":
    B = [.3, 1., 3., 10., 30.]; P = [(0, 0), (0, 1), (1, 1)]; drop = half = 0
    for name, gr, M, br in (("ring of 4, M = 1", ring(4), 1, True), ("ring of 4, M = 2", ring(4), 2, True), ("ring of 4, M = 5", ring(4), 5, False), ("cube, M = 1", cube(), 1, False)):
        r, n = run(gr, M, B, [0., 1., 8.], .5, P, [0, 1], broken=br); a, h = line(name, r, n); drop = max(drop, a); half = max(half, h)
    say(drop > 1, f"control, must fail: term (1+2 pi_0)/lam^2 dropped: quotient {min(drop, 1e9):.3g}"); print(f"INFO  the same term halved: {half:.3f}")
    r, _ = run(ring(4), 1, B, [-4.], .0, P, [0, 1], broken=False); a = max(v[0] for v in r.values()); say(a > 1, f"control, must fail: face term with the wrong sign (K = -4 lam): quotient {a:.2f}")
    a = max(max(v[0] for v in run(ring(4), M, B, [0.], .0, P, [0, 1], broken=False, lock=(1, 1, 1, -1))[0].values()) for M in (1, 2))
    say(a > 1, f"control, must fail: bonds with unequal weights of the two signs (each bond 0 or one fixed sign, product -1 around the ring): quotient {a:.2f}")
    a = max((max(v[0] for v in run(ring(4), 1, B, [0.], .0, P, [0, 1], broken=False, mu=mu)[0].values()), mu) for mu in (.3, .6, 1., 2.))
    print(f"INFO  density not 1/2 (here the proof does not apply): largest quotient {a[0]:.3f} at field {a[1]} lam")
    Adj = np.array([[0, 1, 0, 1], [1, 0, 1, 0], [0, 1, 0, 1], [1, 0, 1, 0.]]); e, U = np.linalg.eigh(Adj); w = 0       # M = 1, hop t = lam/2
    for be in (.1, .3, .6):
        up = sum(.5**k*(U*np.exp(k*be*.5*e)) @ U.T for k in range(1, 400))
        for c in itertools.product((0, 1, -1), repeat=4):
            z, G = solve(4, ring(4).E, c, [.5]*4, [be], range(-60, 61))[be]; G = 2*sum(G)/z
            w = max(w, max(abs(G[x, y])/up[x, y] for x in range(4) for y in range(4) if x != y))
    say(0 < w <= 1, f"bound of Theorem 2 by particle lines, ring of 4, all c: largest quotient {w:.3f}")
    print(f"peak {mem():.0f} MB"); print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
