#!/usr/bin/env python3
"""Program 3 (floating point), no code shared with program 2. States are bit strings; bit 2i = site i, spin up, bit 2i+1 = site i, spin down.
 1. Lemma 2 (one line) on the whole Fock space, L = 2..5
 2. Lemma 6: 3 (X + Y) - F >= 0 on every sector of the chain with two cells
 3. lowest energy, multiplicity and total spin (from S^2) for chains; same table as program 2
 4. d = 2, 2 x 2 cells, high states removed (u = infinity), finite U: lowest energy for N = 0, 1, 2
usage: diag_bits.py [control repulsion|hopping|line|link]"""
import sys, math, itertools, resource
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
CTL = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == 'control' else ''
fails = 0
def ok(c, text):
    global fails
    print(('ok   ' if c else 'BAD  ')+text, flush=True); fails += (not c)
# ---- operators on a list of bit strings with fixed numbers of up and down electrons
def mem(where):
    print(f'peak memory after {where}: {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == "darwin" else 1e3):.0f} MB', file=sys.stderr, flush=True)
def parity(x):
    x = x.copy()
    for k in (32, 16, 8, 4, 2, 1): x ^= x >> k
    return x & 1
class Sector:
    def __init__(s, n, up, dn):
        A = [sum(1 << 2*i for i in c) for c in itertools.combinations(range(n), up)]; B = [sum(2 << 2*i for i in c) for c in itertools.combinations(range(n), dn)]
        s.n = n; s.st = np.sort(np.array([a | b for a in A for b in B], dtype=np.int64)); s.dim = len(s.st)
    def bit(s, j): return (s.st >> j) & 1
    def quad(s, M, spins=(0, 1)):
        """sum over spins of sum_ij M_ij c+_i c_j"""
        R = []; C = []; V = []; dg = np.zeros(s.dim); I = np.arange(s.dim)
        for q in spins:
            for i in range(s.n):
                for j in range(s.n):
                    if abs(M[i, j]) < 1e-14: continue
                    p, r = 2*i+q, 2*j+q
                    if i == j: dg += M[i, i]*s.bit(p); continue
                    k = (s.bit(r) == 1) & (s.bit(p) == 0); t = s.st[k]; lo, hi = min(p, r), max(p, r); mask = (1 << hi)-(1 << (lo+1))
                    R.append(np.searchsorted(s.st, t ^ (1 << p) ^ (1 << r))); C.append(I[k]); V.append(M[i, j]*(1.-2*parity(t & mask)))
        out = sp.diags(dg).tocsr()
        return out+sp.csr_matrix((np.concatenate(V), (np.concatenate(R), np.concatenate(C))), shape=(s.dim,)*2) if V else out
    def double(s): return sum(s.bit(2*i)*s.bit(2*i+1) for i in range(s.n)).astype(float)
    def spin(s, v):
        """total spin from S_z (S_z + 1) + |S+ v|^2"""
        m = (sum(s.bit(2*i)-s.bit(2*i+1) for i in range(s.n))[0])/2; amp = {}
        for i in range(s.n):
            k = (s.bit(2*i+1) == 1) & (s.bit(2*i) == 0)
            for a, b in zip((s.st[k] ^ (3 << 2*i)).tolist(), v[k].tolist()): amp[a] = amp.get(a, 0.)+b
        x = m*(m+1)+sum(b*b for b in amp.values()); return (math.sqrt(1+4*x)-1)/2
# ---- 1. one line
def line(L, a, c):
    n = 2*L; Z = sp.diags([1., -1.]); A = sp.csr_matrix([[0, 1.], [0, 0]]); one = sp.identity(2)
    def op(j):
        m = sp.identity(1, format='csr')
        for i in range(n): m = sp.kron(m, Z if i < j else A if i == j else one, format='csr')
        return m
    f = [op(j) for j in range(n)]; num = [x.T @ x for x in f]; D = [num[2*x] @ num[2*x+1] for x in range(L)]
    T = sum(f[2*x+q].T @ f[2*x+2+q]+f[2*x+2+q].T @ f[2*x+q] for x in range(L-1) for q in (0, 1)); P = 0
    for x in range(L-1):
        s = (f[2*x+1] @ f[2*x+2]-f[2*x] @ f[2*x+3])/math.sqrt(2)                      # singlet annihilator of x, x+1
        single = (num[2*x]+num[2*x+1]-2*D[x]) @ (num[2*x+2]+num[2*x+3]-2*D[x+1]); P = P+single @ s.T @ s @ single
    N = np.rint(sum(num).diagonal()).astype(int); lev = np.sort(2*np.cos(np.pi*np.arange(1, L+1)/(L+1))); E = np.array([lev[:min(k, L)].sum() for k in N])
    return min(np.linalg.eigvalsh((g*T-sp.diags(E)+(4+2*c)*sum(D)+a*P).toarray())[0] for g in (1, -1))
# ---- the chain of cells, vectors written out directly
def chain(L, nu, u, w, lam, t):
    n = 5*L-2; a = np.zeros((L, n)); b = np.zeros((L, n)); D = []                        # cell x: sites 5x, 5x+1, 5x+2; link x: 5x+3, 5x+4
    for x in range(L):
        a[x, 5*x:5*x+3] = 1; b[x, 5*x+1] = 1; b[x, 5*x+2] = -1; e = np.zeros(n); e[5*x:5*x+3] = (-2, 1, 1); D.append(e)
        if x: a[x, 5*x-2] = -nu; a[x, 5*x-1] = nu
        if x < L-1:
            a[x, 5*x+3:5*x+5] = nu
            for i, s in ((3, nu), (4, -nu)): e = np.zeros(n); e[5*x+i] = 1; e[5*x] = -nu; e[5*x+5] = s; D.append(e)
    a /= np.sqrt((a*a).sum(1))[:, None]; b /= math.sqrt(2); D = np.array(D); h = u*D.T @ D+w*b.T @ b
    for x in range(L-1):
        for c, V in ((lam, b), (t, a)): h -= c*(np.outer(V[x], V[x+1])+np.outer(V[x+1], V[x]))
    return h, a, b, D
def lemma6(nu):
    h, a, b, D = chain(2, nu, 0, 0, 0, 0); n = len(h); PD = np.eye(n)-a.T @ a-b.T @ b; low = 9.; cnt = 0; ratio = 0.
    for up in range(1, 5):
        for dn in range(1, up+1):
            S = Sector(n, up, dn)
            if S.dim > 1600: continue
            X = sp.diags(S.double()); Y = S.quad(D.T @ D); F = 0
            for z in range(n):                                                          # Delta'_z+ Delta'_z = n_up(c'_z) n_down(c'_z)
                v = np.eye(n)[z]-PD[z]; F = F+S.quad(np.outer(v, v), (0,)) @ S.quad(np.outer(v, v), (1,))
            e = np.linalg.eigvalsh((3*(X+Y)-F).toarray())[0]; low = min(low, e); cnt += 1
    return low, cnt
def case(L, N, nu, U, u, w, lam, t, tag=''):
    h, a, b, D = chain(L, nu, u, w, lam, t); Ne = L+N; S = Sector(len(h), Ne-Ne//2, Ne//2); H = S.quad(h)+sp.diags(U*S.double())
    lev = np.sort(-2*lam*np.cos(np.pi*np.arange(1, L+1)/(L+1))); f = w*N+lev[:N].sum()
    if S.dim <= 1500: e, v = np.linalg.eigh(H.toarray()); e = e[:2]; v = v[:, :1]
    else:
        if S.dim <= 7000:                                                                    # inverse of H - (f - 1/4)
            lu = sl.splu((H-(f-.25)*sp.identity(S.dim)).tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0., options={'SymmetricMode': True})
            e, v = sl.eigsh(sl.LinearOperator((S.dim,)*2, matvec=lu.solve, dtype=float), k=2, which='LM', v0=np.ones(S.dim)); e = f-.25+1/e
        else: e, v = sl.eigsh(H-(f+1)*sp.identity(S.dim), k=2, which='SA', tol=1e-10, v0=np.random.default_rng(7).normal(size=S.dim)); e = e+f+1
        o = np.argsort(e); e = e[o]; v = v[:, o]
    s = S.spin(v[:, 0]); mult = int(np.sum(abs(e-e[0]) < 1e-6)); good = abs(e[0]-f) < 1e-7 and mult == 1 and abs(s-Ne/2) < 1e-4
    print(f'TAB d=1 L={L} N={N} nu={nu} U={U} u={u} w={w} lam={lam} t={t} E0 = {round(e[0], 6)+0.:.6f} multiplicity {mult}')
    return good, f'{tag}L={L} N={N}: E0 - wN - E(N) = {e[0]-f:+.1e}, multiplicity {mult}, total spin {s:.4f} (expected {Ne/2})'
# ---- 4. two crossing pairs of lines, only the orbitals a and b (u = infinity)
def cross(N, nu, U, w, lam):
    V = 4; links = [(0, 1, 0), (2, 3, 0), (0, 2, 1), (1, 3, 1)]; O = 12; al = 1/math.sqrt(5+4*nu*nu); amp = []; t = np.zeros((O, O))
    for x in range(V):
        z = np.zeros(O); z[x] = al; amp.append(z)
        for j in (0, 1):
            t[4+2*x+j, 4+2*x+j] = w
            for s in (1, -1): z = np.zeros(O); z[x] = al; z[4+2*x+j] = s/math.sqrt(2); amp.append(z)
    for x, y, j in links:
        t[4+2*x+j, 4+2*y+j] = t[4+2*y+j, 4+2*x+j] = -lam
        for s in (1, -1): z = np.zeros(O); z[x] = nu*al; z[y] = -s*nu*al; amp.append(z)
    Ne = V+N; S = Sector(O, Ne-Ne//2, Ne//2); T = S.quad(t); f = w*N+np.sort(np.linalg.eigvalsh(t[4:, 4:]))[:N].sum()-w*N
    W = [(S.quad(np.outer(z, z), (0,)), S.quad(np.outer(z, z), (1,))) for z in amp]
    want = math.comb(4, N); e = []; Q = []                                                   # one eigenvector after the other; those found are moved up by 9
    mv = lambda p: T @ p+U*sum(A @ (B @ p) for A, B in W)-(f+1)*p+9*sum(q*(q @ p) for q in Q)
    for i in range(want+1):
        x, v = sl.eigsh(sl.LinearOperator((S.dim,)*2, matvec=mv, dtype=float), k=1, which='SA', tol=1e-10, v0=np.random.default_rng(4+i).normal(size=S.dim)); e.append(x[0]+f+1); Q.append(v[:, 0])
    m = int(np.sum(abs(np.array(e)-e[0]) < 1e-6)); ok(abs(e[0]-f) < 1e-7 and m == want, f'd=2, 2 x 2 cells, u = infinity, U={U} w={w} lam={lam} N={N}: E0 - wN - E(N) = {e[0]-f:+.1e}, multiplicity {m} (expected {want}), next level +{e[-1]-e[0]:.4f}')
if CTL:
    if CTL == 'line':
        x, y = line(3, 0, 2), line(3, 2, -2)
        if x < -.1 and y < -.1: print(f'without the singlet term {x:.3f}, without the double occupancy term {y:.3f}\nREFUSED: line'); sys.exit(3)
        print('CONTROL NOT REFUSED'); sys.exit(0)
    good, text = case(*{'repulsion': (3, 1, .6, 0., 8., .5, .2, 0.), 'hopping': (3, 2, .6, 8., 8., .5, .8, 0.), 'link': (3, 0, 0., 8., 8., .5, .1, 0.)}[CTL]); print(text)
    if good: print('CONTROL NOT REFUSED'); sys.exit(0)
    print(f'REFUSED: {CTL}'); sys.exit(3)
for L in (2, 3, 4, 5):
    for a, c in ((2, 2),)+(((4, 1), (1, 4)) if L < 5 else ()): r = line(L, a, c); ok(r > -1e-10, f'Lemma 2, L={L}, (xi,eta)=({a},{c}), both signs of the hopping, whole Fock space: lowest eigenvalue {r:+.1e}')
mem('Lemma 2')
for nu in (.6, 1.): r, k = lemma6(nu); ok(r > -1e-10, f'Lemma 6, two cells, nu={nu}: 3(X+Y) - F on {k} sectors, lowest eigenvalue {r:+.1e}')
mem('Lemma 6')
for lam, t in ((.1, .05), (-.12, 0.)):
    for L, Ns in ((2, (0, 1, 2)), (3, (0, 1))):
        for N in Ns: ok(*case(L, N, .6, 200., 200., 1., lam, t, '[proved range] '))
mem('chains, proved range')
for N in (0, 1, 2): ok(*case(3, N, .6, 8., 8., .5, .2, .05, '[outside] '))
mem('chains, outside')
for N in (0, 1, 2): cross(N, .6, 8., .5, .1)
print('RESULT PASS' if not fails else f'RESULT FAIL {fails}'); mem('all'); sys.exit(1 if fails else 0)
