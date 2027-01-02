# Gaussian domination and the second order identity, tested in the variables of the proof (words on bonds), at a finite number n of time steps.
# Ring of four vertices = one face. Z(h) = sum_j k^j/j! Tr prod_x F_j W(h_l), W(h) = v^(1/2) exp(h B) v^(1/2). Floating point; not used in the proof.
import numpy as np, itertools, math, sys, resource
bad = 0
def say(ok, text):
    global bad
    bad += (not ok); print(("PASS " if ok else "FAIL ") + text, flush=True)
def mem():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == "darwin" else 2**10)
    if m > 280: print("FAIL memory"); sys.exit(1)
    return m
def spin(S):
    d = int(2*S+1); m = np.array([S-i for i in range(d)]); sp = np.zeros((d, d))
    for i in range(1, d): sp[i-1, i] = math.sqrt(S*(S+1)-m[i]*(m[i]+1))
    return (sp+sp.T)/2, (sp-sp.T)/2j, np.diag(m)
def sectors(M):                      # spins of M spins 1/2 with multiplicities
    out = []
    for k in range(M//2+1): out.append((M/2-k, math.comb(M, k)-(math.comb(M, k-1) if k else 0)))
    return out
def words(nl, R, par):
    res = []
    def rec(i, left, w):
        if i == nl:
            if (R-left) % 2 == par: res.append(tuple(w))
            return
        for a in range(left+1): rec(i+1, left-a, w+[a])
    rec(0, R, []); return sorted(res, key=sum)
class Model:
    # letters: (group f, component a, time step k) -> 2n f + 2k + a
    def __init__(s, M, n, lam, beta, kf, bw, R, mu=0., pw=None, empty=1.0):
        s.__dict__.update(M=M, n=n, lam=lam, beta=beta, kf=kf, bw=bw, R=R, mu=mu, empty=empty)
        s.pw = pw or [(.25, .25)]*4          # probabilities of c = +1, -1 on each bond; the rest is c = 0
        s.de = beta/n; s.sp = [(spin(S), mult) for S, mult in sectors(M)]; s.cache = {}
        s.W = [words(4*n, R, p) for p in (0, 1)]
        s.nj = 1 if kf == 0 else 60
    def tr(s, p):                            # time ordered trace for one group
        if p not in s.cache:
            t = 0
            for (S1, S2, S3), mult in s.sp:
                X = np.eye(len(S1), dtype=complex)
                for k in range(s.n): X = X @ np.linalg.matrix_power(S1.astype(complex), p[2*k]) @ np.linalg.matrix_power(S2, p[2*k+1])
                t += mult*np.trace(X @ np.diag(np.exp(s.mu*np.diag(S3))))
            s.cache[p] = t
        return s.cache[p]
    def prep(s, phi, psi):
        s.F, s.v, s.B = {}, {}, {}
        for cl in ("0", "e", "o"):           # j = 0, j even > 0, j odd
            if s.nj == 1 and cl != "0": continue
            W = s.W[cl == "o"]; N = len(W); h = 2*s.n
            a = np.array(W); f = np.array([math.prod(math.factorial(x) for x in w) for w in W], float); tot = a.sum(1)
            F = np.zeros((N, N), complex if s.mu else float)
            for i in range(N):
                for j in range(i, N):
                    p = tuple(a[i]+a[j]); t = s.tr(p[:h])*s.tr(p[h:]); F[i, j] = F[j, i] = t if s.mu else t.real
            F *= np.sqrt(s.de)**(tot[:, None]+tot[None, :])/np.sqrt(f[:, None]*f[None, :])
            if cl == "0": F[0, 0] += s.bw
            s.F[cl] = F; ix = {w: i for i, w in enumerate(W)}
            A = np.zeros((N, N))
            for i, w in enumerate(W):
                for k in range(s.n):
                    for q in range(s.n):
                        u = list(w); u[2*k] += 1; u[h+2*q] += 1; u = tuple(u)
                        if u in ix: A[i, ix[u]] += phi[k]*psi[q]*math.sqrt(u[2*k]*u[h+2*q])
            s.v[cl], s.B[cl] = [], []
            for l, (pl, mi) in enumerate(s.pw):
                if l and s.pw[l] == s.pw[l-1]: s.v[cl].append(s.v[cl][-1]); s.B[cl].append(s.B[cl][-1]); continue
                v = s.lam**tot*(pl+mi*(-1.)**(tot+(cl == "o")))
                if cl == "0": v = v+(1-pl-mi)*(tot == 0)*s.empty
                K = A.T*v[None, :]-v[:, None]*A; r = np.sqrt(v); s.v[cl].append(v); s.B[cl].append(K/r[:, None]/r[None, :])
        s.eig = {}
        for cl in s.B:
            s.eig[cl] = []
            for l, B in enumerate(s.B[cl]): s.eig[cl].append(s.eig[cl][-1] if l and s.B[cl][l-1] is B else np.linalg.eigh(1j*B))
        mem()
    def js(s):
        for j in range(s.nj): yield ("0" if j == 0 else "eo"[j % 2]), s.kf**j/math.factorial(j)
    def Z(s, h):
        z = 0
        memo = {}
        for cl, wj in s.js():
            if cl not in memo:
                X = None
                for l in range(4):
                    w, U = s.eig[cl][l]; C = ((U*np.exp(-1j*h[l]*w)) @ U.conj().T).real; r = np.sqrt(s.v[cl][l])
                    Y = s.F[cl] @ (r[:, None]*C*r[None, :]); X = Y if X is None else X @ Y
                memo[cl] = np.trace(X).real
            z += wj*memo[cl]
        return z
    def hess(s):                             # second derivative of Z(h) at h = 0 from the words
        H = np.zeros((4, 4)); z = 0
        memo = {}
        for cl, wj in s.js():
            if cl not in memo:
                F = s.F[cl]; G = []; K1 = []; K2 = []
                for l in range(4):
                    r = np.sqrt(s.v[cl][l]); B = s.B[cl][l]
                    G.append(F*s.v[cl][l][None, :]); K1.append(F @ (r[:, None]*B*r[None, :])); K2.append(F @ (r[:, None]*(B @ B)*r[None, :]))
                def t(M): return np.sum((M[0] @ M[1])*(M[2] @ M[3]).T).real
                h = np.zeros((4, 4))
                for l in range(4):
                    for m in range(l, 4):
                        Q = list(G)
                        if l == m: Q[l] = K2[l]
                        else: Q[l] = K1[l]; Q[m] = K1[m]
                        h[l, m] = h[m, l] = t(Q)
                memo[cl] = (h, t(G))
            H += wj*memo[cl][0]; z += wj*memo[cl][1]
        return H/z, z
    def traces(s, phi, psi):                 # the same second derivative from traces over spins: (left side) - (right side of Theorem 3)
        (S1, S2, S3) = [np.zeros((2**s.M,)*2, complex) for _ in range(3)]
        half = spin(.5)
        for i in range(s.M):
            for q, X in enumerate((S1, S2, S3)): X += np.kron(np.kron(np.eye(2**i), half[q]), np.eye(2**(s.M-1-i)))
        d = 2**s.M; n = s.n
        def at(X, x): return np.kron(np.kron(np.eye(d**x), X), np.eye(d**(3-x)))
        a1 = [at(S1, x) for x in range(4)]; a2 = [at(S2, x) for x in range(4)]; Z = 0
        PP = np.zeros((4, 4)); cQ = np.zeros(4); p0 = np.zeros(4); PP0 = np.zeros(4)
        for g in itertools.product((0, 1), repeat=4):
            for c in itertools.product((0, 1, -1), repeat=4):
                w = s.bw**(4-sum(g))*math.exp(s.kf*math.prod(c)*math.prod(g))*math.prod(s.pw[l][0] if c[l] == 1 else s.pw[l][1] if c[l] == -1 else 1-sum(s.pw[l]) for l in range(4))
                if w == 0: continue
                H1 = sum(c[l]*g[l]*g[(l+1) % 4]*a1[l] @ a1[(l+1) % 4] for l in range(4)); H2 = sum(c[l]*g[l]*g[(l+1) % 4]*a2[l] @ a2[(l+1) % 4] for l in range(4))
                U = []
                for H in (H1, H2):
                    e, V = np.linalg.eigh(H+0*np.eye(d**4)); U.append((V*np.exp(s.de*s.lam*e)) @ V.conj().T)
                st = U[0] @ U[1]; no = d**(-(4-sum(g)))
                pw = [np.linalg.matrix_power(st, k) for k in range(n+1)]; z = np.trace(pw[n]).real*no
                G = np.zeros((n, n, 4, 4))
                for k in range(n):
                    for q in range(k, n):
                        for x in range(4):
                            for y in range(4):
                                if not g[x]*g[y]: continue
                                if k == q: M = a1[x] @ a1[y] @ U[0] @ U[1] @ pw[n-1]
                                else: M = a1[x] @ U[0] @ U[1] @ pw[q-k-1] @ a1[y] @ U[0] @ U[1] @ pw[n-1-(q-k)]
                                G[k, q, x, y] = np.trace(M).real*no; G[q, k, y, x] = G[k, q, x, y]
                gf = s.de*np.einsum("k,q,kqxy->xy", phi, phi, G); gp = s.de*np.einsum("k,q,kqxy->xy", psi, psi, G)
                Z += w*z*z; PP += w*gf*gp
                for l in range(4):
                    y = (l+1) % 4; cQ[l] += w*c[l]*(gf[l, y]+gp[l, y])*z
                    if c[l] == 0: p0[l] += w*z*z; PP0[l] += w*gf[l, y]*gp[l, y]
        g4 = np.array([[(x == l)*1.-(x == (l+1) % 4) for x in range(4)] for l in range(4)])
        L = g4 @ (PP/Z) @ g4.T; Rr = (1+2*p0/Z)/s.lam**2+cQ/Z/s.lam-PP0/Z
        return L, Rr, Z
if __name__ == "__main__":
    rng = np.random.default_rng(5); s2 = 1/math.sqrt(2)
    cases = [("M=1 n=1", 1, 1, 2., .8, 0., .3, (4, 6, 8), [1.], [1.]), ("M=1 n=1, face term", 1, 1, 2., .8, .8, .3, (4, 6, 8), [1.], [1.]), ("M=2 n=1, face term", 2, 1, 2., .4, .8, .5, (4, 6, 8), [1.], [1.]),
             ("M=1 n=2, phi=const psi=alternating", 1, 2, 2., .3, .6, .3, (2, 3, 4), [s2, s2], [s2, -s2]), ("M=1 n=2, phi=psi=const", 1, 2, 2., .3, 0., .3, (2, 4), [s2, s2], [s2, s2])]
    for name, M, n, lam, beta, kf, bw, R, phi, psi in cases:
        errs = []
        for r in R:
            m = Model(M, n, lam, beta, kf, bw, r); m.prep(phi, psi); H, z = m.hess()
            if r == R[0]: L, Rr, Z = m.traces(phi, psi); D = L-np.diag(Rr)
            errs.append(abs(H-D).max()/abs(D).max())
        say(errs[-1] < 3e-3 and errs[-1] < errs[0] and abs(z/Z-1) < 1e-3, f"{name}: second derivative from words = (left - right side of Theorem 3) from traces; relative difference for words up to length {R}: " + ", ".join(f"{e:.1e}" for e in errs) + f"; Z {z/Z-1:+.1e}")
        ev = np.linalg.eigvalsh(H).max(); z0 = m.Z(np.zeros(4)); q = max(m.Z(rng.uniform(-1, 1, 4)*a)/z0 for a in (.1, .5, 1, 3) for _ in range(25 if n == 1 else 6))
        say(ev <= 1e-10 and q <= 1+1e-12, f"{name}: largest eigenvalue of the second derivative {ev:.4f} <= 0; largest Z(h)/Z(0) over random fields {q:.6f} <= 1")
    # controls that must fail
    m = Model(1, 1, 2., .8, 0., .3, 8); L, Rr, Z = m.traces([1.], [1.]); m.prep([1.], [1.]); H, _ = m.hess()
    p0 = None
    for fac, t in ((0., "term 1/lam^2 dropped"), (.5, "term 1/lam^2 halved")):
        # Rr contains (1+2 pi0)/lam^2; pi0 is read from the traces of the same model
        sub = Rr-(1-fac)*const if p0 is not None else None
        if sub is None:
            # pi0 from the words: weight of c_0 = 0
            mm = Model(1, 1, 2., .8, 0., .3, 8, pw=[(0., 0.)]+[(.25, .25)]*3); _, _, Z0 = mm.traces([1.], [1.]); p0 = .5*Z0/Z; const = (1+2*p0)/4; sub = Rr-(1-fac)*const
        say(abs(H-(L-np.diag(sub))).max()/abs(H).max() > .05, f"control, must fail: {t}: the identity is wrong by {abs(H-(L-np.diag(sub))).max()/abs(H).max():.2f}")
    def worst(**kw):
        b = (-9, None)
        for beta in (1., 2., 4.):
            m = Model(1, 1, 1., beta, kw.get("kf", 0.), 0., 8, mu=kw.get("mu", 0.), pw=kw.get("pw")); m.prep([1.], [1.]); H, z = m.hess(); b = max(b, (np.linalg.eigvalsh(H).max(), beta))
        return b
    e = worst(pw=[(.5, .0), (.5, 0.), (.5, 0.), (.01, .49)]); print(f"INFO  signs of the bonds with fixed unequal weights, product -1 around the ring (the proof does not apply): largest second derivative {e[0]:+.3f} (beta = {e[1]})")
    e = worst(mu=1.); say(e[0] > 1e-3, f"control, must fail: density not 1/2 (field 1 in units T): second derivative {e[0]:+.3f} > 0 (beta = {e[1]})")
    print(f"peak {mem():.0f} MB"); print("RESULT: all passed" if not bad else f"RESULT: {bad} FAILED")
