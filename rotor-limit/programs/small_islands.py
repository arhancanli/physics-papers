# Two small islands of hard-core lattice bosons with nearest-neighbour hopping, a charging energy put in by hand and weak tunnelling.
# Occupation basis, no symmetry, no truncation, double precision.  A vector with N_A+N_B = 2 N0 is a dict j -> matrix X_j
# (rows: configurations of A with N0+j particles, columns: configurations of B with N0-j).
# usage: python3 -I small_islands.py            tests, last line RESULT PASS
#        python3 -I small_islands.py control    three false variants, last line RESULT CONTROLS REFUTED
# These sizes are far from the limit L -> infinity.  The program tests identities and the structure, not the theorems.
import itertools, sys
import numpy as np
BAD = []
def need(ok, text):
    if not ok: BAD.append(text); print('BAD', text)
def torus(dims):
    S = list(itertools.product(*map(range, dims))); I = {s: i for i, s in enumerate(S)}; B = set()
    for s in S:
        for a in range(len(dims)):
            t = list(s); t[a] = (t[a]+1) % dims[a]; t = tuple(t)
            if t != s: B.add(tuple(sorted((I[s], I[t]))))
    return S, sorted(B)
class Island:
    def __init__(s, dims):
        s.S, s.B = torus(dims); s.V = V = len(s.S)
        s.c = {N: [sum(1 << i for i in q) for q in itertools.combinations(range(V), N)] for N in range(V+1)}
        s.ix = {N: {c: k for k, c in enumerate(s.c[N])} for N in s.c}; s.E = {}; s.psi = {}; s.K = {}
        for N in range(V+1):
            n = len(s.c[N]); K = np.zeros((n, n))
            for k, c in enumerate(s.c[N]):
                for i, j in s.B:
                    if ((c >> i) ^ (c >> j)) & 1: K[s.ix[N][c ^ (1 << i) ^ (1 << j)], k] -= 1
            w, U = np.linalg.eigh(K); s.K[N] = K; s.E[N] = w[0]; s.psi[N] = U[:, 0]*np.sign(U[:, 0].sum())
    def lower(s, N, sites):     # sum over the sites of S^-_x, from N to N-1 particles
        M = np.zeros((len(s.c[N-1]), len(s.c[N])))
        for k, c in enumerate(s.c[N]):
            for i in sites:
                if (c >> i) & 1: M[s.ix[N-1][c ^ (1 << i)], k] += 1
        return M
class Two:
    def __init__(s, isl, N0, plane):
        s.i = isl; s.N0 = N0; V = isl.V; s.js = [j for j in range(-N0, N0+1) if 0 <= N0+j <= V and 0 <= N0-j <= V]
        P = [k for k, x in enumerate(isl.S) if x[0] == 0]; groups = [[k] for k in P] if plane else [list(range(V))]
        s.norm = len(P) if plane else V**2
        s.up = [{j: (isl.lower(N0+j+1, g).T, isl.lower(N0-j, g)) for j in s.js if j+1 in s.js} for g in groups]
    def W(s, x):
        y = {j: np.zeros_like(x[j]) for j in s.js}
        for g in s.up:
            for j, (a, b) in g.items(): y[j+1] += a@x[j]@b.T/s.norm
        return y
    def Wt(s, x):
        y = {j: np.zeros_like(x[j]) for j in s.js}
        for g in s.up:
            for j, (a, b) in g.items(): y[j] += a.T@x[j+1]@b/s.norm
        return y
    def K0(s, x): return {j: s.i.K[s.N0+j]@x[j]+x[j]@s.i.K[s.N0-j]-2*s.i.E[s.N0]*x[j] for j in s.js}
    def H(s, x, E4, ng, J):
        k = s.K0(x); w = s.W(x); v = s.Wt(x); return {j: k[j]+E4*(j-ng)**2*x[j]-J/2*(w[j]+v[j]) for j in s.js}
def dot(x, y): return sum(np.vdot(x[j], y[j]) for j in x)
def axpy(a, x, y): return {j: y[j]+a*x[j] for j in y}
def sc(a, x): return {j: a*x[j] for j in x}
def lanczos(op, q, m):
    q = sc(1/np.sqrt(dot(q, q).real), q); Q = [q]; al = []; be = []
    for k in range(m):
        z = op(Q[-1]); al.append(dot(Q[-1], z).real)
        for _ in range(2):
            for p in Q: z = axpy(-dot(p, z), p, z)
        b = np.sqrt(dot(z, z).real)
        if b < 1e-9 or k == m-1: break
        be.append(b); Q.append(sc(1/b, z))
    k = len(al); w, U = np.linalg.eigh(np.diag(al)+np.diag(be[:k-1], 1)+np.diag(be[:k-1], -1)); return w, U, Q[:k]
def rotor(E4, EJ, ng, D2=0., m=25):
    j = np.arange(-m, m+1); w, U = np.linalg.eigh(np.diag(E4*(j-ng)**2+D2*j**2)-EJ/2*(np.eye(2*m+1, k=1)+np.eye(2*m+1, k=-1))); return j, w, U
def fold(phase):    # basis e, c, s, d of Section 3; phase = 1j in the paper; returns the entries and the number of channels of one bond
    b = 1/np.sqrt(2); F = np.array([[1, 0, 0, 0], [0, b, -phase*b, 0], [0, b, phase*b, 0], [0, 0, 0, 1]], complex); sm = np.array([[0, 1.], [0, 0]])
    s1 = np.kron(sm, np.eye(2)); s2 = np.kron(np.eye(2), sm); FF = np.kron(F, F)
    M = FF.conj().T@sum(np.kron(s.T, s)+np.kron(s, s.T) for s in (s1, s2))@FF
    I = F.conj().T@(1j*(s1.T@s2-s2.T@s1))@F; T = np.zeros((4, 4)); T[1, 2] = T[2, 1] = 1
    return abs(M.imag).max() < 1e-12, sorted({float(x) for x in np.round(M.real.ravel(), 9)+0.}), int(round(abs(M).sum()/2)), abs(I-T).max() < 1e-12
def classes(pairs):  # connectedness of the mobile configurations on the open 3 x 3 square, by propagation of the smallest label
    n = 9; X = np.arange(4**n, dtype=np.int32); lab = X.copy(); e, c, s, d = range(4); mv = []
    for a in (c, s): mv += [((a, e), (e, a)), ((a, d), (d, a))]+([((a, a), (d, e)), ((a, a), (e, d))] if pairs else [])
    bonds = [(3*r+k, 3*r+k+1) for r in range(3) for k in range(2)]+[(3*r+k, 3*r+k+3) for r in range(2) for k in range(3)]
    while True:
        old = lab.sum(dtype=np.int64)
        for i, j in bonds:
            q = ((X >> (2*i)) & 3)*4+((X >> (2*j)) & 3)
            for u, v in mv:
                m = X[q == u[0]*4+u[1]]; t = m+((v[0]-u[0]) << (2*i))+((v[1]-u[1]) << (2*j)); z = np.minimum(lab[m], lab[t]); lab[m] = z; lab[t] = z
        if lab.sum(dtype=np.int64) == old: break
    mob = np.zeros(4**n, bool); N = np.zeros(4**n, np.int32); ps = np.zeros(4**n, np.int32)
    for i in range(n): x = (X >> (2*i)) & 3; mob |= (x == e) | (x == d); N += np.array([0, 1, 1, 2], np.int32)[x]; ps ^= (x == s)
    return len(np.unique(lab[mob])), len(np.unique((N*2+ps)[mob]))
def islands(control):
    for dims, N0 in [((2, 2, 2), 4), ((3, 3), 4)]:
        I = Island(dims); V = I.V; Sm = I.lower(N0, range(V)); n0 = np.sum((Sm@I.psi[N0])**2)/V**2; D2 = I.E[N0+1]+I.E[N0-1]-2*I.E[N0]
        left = 1-(I.psi[N0-1]@Sm@I.psi[N0])**2/(n0*V**2); mn = min(I.E[N+1]+I.E[N-1]-2*I.E[N] for N in range(1, V))
        print(f"island {dims}, N={N0}: n0={n0:.4f}  V*(second difference of E)={V*D2:.3f}  smallest second difference={mn:.3f}  V*leftover={V*left:.4f}", flush=True)
        need(mn > 0, 'convexity')
        for plane in (False, True):
            T = Two(I, N0, plane); P = {j: np.zeros((len(I.c[N0+j]), len(I.c[N0-j]))) for j in T.js}; P[0] = np.outer(I.psi[N0], I.psi[N0])
            v = T.W(P); w2 = dot(v, v); u = T.Wt(v)
            X = lambda x: axpy(.7, T.Wt(x), axpy(.3, T.W(T.W(x)), T.W(x))); Xs = lambda x: axpy(.7, T.W(x), axpy(.3, T.Wt(T.Wt(x)), T.Wt(x)))
            C = lambda x: axpy(-1, X(T.K0(x)), T.K0(X(x))); lhs = dot(X(P), T.K0(X(P)))+dot(Xs(P), T.K0(Xs(P))); r = axpy(-1, C(Xs(P)), Xs(C(P))); rhs = dot(P, r)
            print(f"  {'plane contact' if plane else 'uniform tunnelling'}: |W psi|^2={w2:.4f} (n0^2={n0**2:.4f}), relative variance of W*W={dot(u, u)/w2**2-1:.4f}, identity (D): {lhs:.8f} = {rhs:.8f}")
            need(abs(lhs-rhs) < 1e-8, 'identity (D)')
            for E4, EJ, ng in [(.4, .4, 0.), (.1, .5, .25)]:
                op = lambda x: T.H(x, E4, ng, EJ/n0); w, U, Q = lanczos(op, axpy(1, T.Wt(P), axpy(1, T.W(P), P)), 24); E0 = w[0]
                Om = {j: sum(U[k, 0]*Q[k][j] for k in range(len(Q))) for j in T.js}; res = axpy(-E0, Om, op(Om)); nb = sum(j*np.sum(Om[j]**2) for j in T.js)
                need(np.sqrt(dot(res, res)) < 1e-4, 'ground vector')
                tw, tU, _ = lanczos(op, {j: (j-nb)*Om[j] for j in T.js}, 24); i = np.argmax(tU[0]**2); line = tw[i]-E0
                a, b = rotor(E4, EJ, ng)[1], rotor(E4, EJ, ng, D2)[1]; bare, cor = a[1]-a[0], b[1]-b[0]
                print(f"    4E_C={E4} E_J={EJ} n_g={ng}: strongest line {line:.4f} | rotor {bare:.4f} | rotor with the curvature of the islands {cor:.4f}", flush=True)
                if control: CON.append(abs(line-bare)/bare > .5)
                else: need(abs(line-cor)/cor < .02, 'rotor with curvature')
            if control: continue
            j, hw, hv = rotor(.4, 1., 0., D2); w, U, Q = lanczos(lambda x: T.H(x, .4, 0., 1./n0), P, 24)
            for t in (2., 5.):
                c = U@(np.exp(-1j*t*w)*U[0]); z = [np.sum(abs(sum(c[k]*Q[k][n] for k in range(len(Q))))**2) for n in (0, 1)]; d = abs(hv@(np.exp(-1j*t*hw)*hv[25]))**2
                print(f"    motion, t={t}: P(n=0), P(n=1) = {z[0]:.4f} {z[1]:.4f} | rotor with the curvature {d[25]:.4f} {d[26]:.4f}"); need(max(abs(z[0]-d[25]), abs(z[1]-d[26])) < .025, 'motion')
CON = []
if sys.argv[1:] == ['control']:
    real, ent, ch, I = fold(1.); print('fold without the factor i: entries of the hopping', ent); a = min(ent) < 0
    n, m = classes(False); print(f'moves without (a,a) <-> (d,e): {n} classes for {m} values of (particles, parity)'); b = n > m
    islands(True); c = all(CON); print('rotor without the curvature of these small islands is off by more than 50 per cent in all cases:', c)
    print('RESULT CONTROLS REFUTED' if a and b and c and not BAD else 'RESULT BAD')
else:
    real, ent, ch, I = fold(1j); print(f'fold: real {real}, entries of the hopping {ent}, channels {ch}, operator I as stated {I}'); need(real and ent == [0., 1.] and ch == 8 and I, 'fold')
    n, m = classes(True); print(f'connectedness on the open 3 x 3 square: {n} classes for {m} values of (particles, parity)'); need(n == m, 'connectedness')
    islands(False); print('RESULT PASS' if not BAD else 'RESULT BAD')
