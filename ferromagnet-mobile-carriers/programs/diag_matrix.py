#!/usr/bin/env python3
"""Program 2 (floating point). The model of Section 2 for d = 1, 2 by exact diagonalisation; a state is a matrix (up configurations) x (down configurations).
 1. lowest energy and its multiplicity in the sector of smallest |S_z| (it contains every multiplet) against wN + E(N) and the count of Theorem 1
 2. the operator inequality of Theorem 1 (d) on whole sectors, inside and outside the range of the theorem
usage: diag_matrix.py [control repulsion|hopping|band|link]"""
import sys, itertools, math, resource
import numpy as np
from scipy.sparse import csr_matrix, identity, kron, diags
from scipy.sparse.linalg import LinearOperator, eigsh, splu
CTL = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == 'control' else ''
bad = 0
def ok(c, text):
    global bad
    print(('ok   ' if c else 'BAD  ') + text, flush=True); bad += (not c)
def onebody(d, L, nu, u, w, lam, t):
    cells = list(itertools.product(range(L), repeat=d)); ix = {}
    def s(k): return ix.setdefault(k, len(ix))
    links = [(x, x[:j]+(x[j]+1,)+x[j+1:], j) for x in cells for j in range(d) if x[j]+1 < L]
    for x in cells:
        s((x, 0))
        for j in range(d): s((x, j, 1)); s((x, j, -1))
    for l in links: s((l, 1)); s((l, 2))
    n = len(ix); v = lambda e: np.array([sum(c for k, c in e if ix[k] == i) for i in range(n)], float)
    A = {}; B = {}; D = []
    for x in cells:
        e = [((x, 0), 1)]+[((x, j, q), 1) for j in range(d) for q in (1, -1)]
        for l in links:
            if l[0] == x: e += [((l, 1), nu), ((l, 2), nu)]
            if l[1] == x: e += [((l, 1), -nu), ((l, 2), nu)]
        A[x] = v(e); A[x] /= np.linalg.norm(A[x])
        for j in range(d): B[x, j] = v([((x, j, 1), .5**.5), ((x, j, -1), -.5**.5)]); D.append(v([((x, j, 1), 1), ((x, j, -1), 1), ((x, 0), -2)]))
    for l in links: D += [v([((l, 1), 1), ((l[0], 0), -nu), ((l[1], 0), nu)]), v([((l, 2), 1), ((l[0], 0), -nu), ((l[1], 0), -nu)])]
    Y = sum(np.outer(q, q) for q in D); h = u*Y+w*sum(np.outer(q, q) for q in B.values()); T = np.zeros((n, n))
    for x, y, j in links:
        o = np.outer(B[x, j], B[y, j]); p = np.outer(A[x], A[y]); T -= lam*(o+o.T)+t*(p+p.T)
    return h+T, Y, list(A.values())
def lift(h, k):
    n = len(h); c = list(itertools.combinations(range(n), k)); ix = {s: i for i, s in enumerate(c)}; r = []; q = []; v = []
    nz = [[x for x in range(n) if x != y and abs(h[x, y]) > 1e-14] for y in range(n)]
    for j, s in enumerate(c):
        r.append(j); q.append(j); v.append(sum(h[y, y] for y in s))
        for p, y in enumerate(s):
            for x in nz[y]:
                if x in s: continue
                m = tuple(sorted(set(s)-{y} | {x})); r.append(ix[m]); q.append(j); v.append(h[x, y]*(-1)**(p+m.index(x)))
    return csr_matrix((v, (r, q)), shape=(len(c),)*2)
def occ(n, k):
    c = list(itertools.combinations(range(n), k)); o = np.zeros((len(c), n))
    for i, s in enumerate(c): o[i, list(s)] = 1
    return o
def matrix(h, U, nu_, nd):
    n = len(h); X = lift(h, nu_); Z = lift(h, nd); D = (U*(occ(n, nu_) @ occ(n, nd).T)).ravel()
    return (kron(X, identity(Z.shape[0]))+kron(identity(X.shape[0]), Z)+diags(D)).tocsr()
def lowest(h, U, nu_, nd, k, guess):
    n = len(h); dim = math.comb(n, nu_)*math.comb(n, nd)
    if dim <= 2000: return np.linalg.eigvalsh(matrix(h, U, nu_, nd).toarray())[:k]
    if dim <= 7000:                                                                          # inverse of H - (guess - 0.3)
        lu = splu((matrix(h, U, nu_, nd)-(guess-.3)*identity(dim)).tocsc(), permc_spec='MMD_AT_PLUS_A', diag_pivot_thresh=0., options={'SymmetricMode': True})
        e = eigsh(LinearOperator((dim, dim), matvec=lu.solve, dtype=float), k=k, which='LM', v0=np.ones(dim))[0]; return np.sort(guess-.3+1/e)
    X = lift(h, nu_); Z = lift(h, nd).T.tocsr(); D = U*(occ(n, nu_) @ occ(n, nd).T); a, b = D.shape
    def mv(p): p = p.reshape(a, b); return (X @ p+(Z.T @ p.T).T+D*p-(guess+1)*p).ravel()                     # the level looked for sits at -1
    v0 = np.random.default_rng(2).normal(size=a*b); m = 2*k+14 if dim < 500000 else 2*k+10
    return np.sort(eigsh(LinearOperator((a*b, a*b), matvec=mv, dtype=float), k=k, which='SA', tol=1e-9, ncv=m, v0=v0, maxiter=20000)[0])+guess+1
def levels(d, L, lam): return np.sort(np.repeat(2*lam*np.cos(np.pi*np.arange(1, L+1)/(L+1)), d*L**(d-1)))
def case(d, L, N, nu, U, u, w, lam, t, tag=''):
    h, _, _ = onebody(d, L, nu, u, w, lam, t); Ne = L**d+N; lev = levels(d, L, lam); f = w*N+lev[:N].sum(); g = d*L**(d-1)
    want = 1 if N == 0 else math.comb(g, int(np.sum(abs(lev[:N]-lev[N-1]) < 1e-9)))
    e = lowest(h, U, Ne-Ne//2, Ne//2, want+1, f); mult = int(np.sum(abs(e-e[0]) < 1e-6)); good = abs(e[0]-f) < 1e-7 and mult == want
    print(f'TAB d={d} L={L} N={N} nu={nu} U={U} u={u} w={w} lam={lam} t={t} E0 = {round(e[0], 6)+0.:.6f} multiplicity {mult}')
    return good, f'{tag}d={d} L={L} N={N}: E0 - wN - E(N) = {e[0]-f:+.1e}, multiplicity {mult} (expected {want}), next level +{e[-1]-e[0]:.4f}'
if CTL:
    c = {'repulsion': (1, 3, 1, .6, 0., 8., .5, .2, 0.), 'hopping': (1, 3, 2, .6, 8., 8., .5, .8, 0.), 'band': (1, 2, 1, .6, 8., 8., 6., .1, 0.), 'link': (1, 3, 0, 0., 8., 8., .5, .1, 0.)}[CTL]
    good, text = case(*c); print(text)
    if good: print('CONTROL NOT REFUSED'); sys.exit(0)
    print(f'REFUSED: {CTL}'); sys.exit(3)
for lam, t in ((.1, .05), (-.12, 0.)):                                                       # inside the range of the theorem
    for L, Ns in ((2, (0, 1, 2)), (3, (0, 1))):
        for N in Ns: ok(*case(1, L, N, .6, 200., 200., 1., lam, t, '[proved range] '))
for N in (0, 1, 2): ok(*case(1, 3, N, .6, 8., 8., .5, .2, .05, '[outside] '))
ok(*case(2, 2, 0, .6, 8., 8., .5, .1, .03, "[outside] "))
def inequality(L, nu, U, u, w, lam, t):
    d = 1; G = 1+2*d+4*d*nu*nu; C = max((4*d+2)*G*G+80*d, 1.5*G*G/nu**4); mu = min(U, u); eps = abs(lam)+abs(t)
    d1 = 1-((3*G*G+1)*w+(3*C+2)*eps)/mu; d2 = w-(4*d+2)*abs(lam)-4*d*abs(t); h, Y, A = onebody(d, L, nu, u, w, lam, t); n = len(h); low = 9.; cnt = 0
    for N in range(0, d*L**d+1):
        Ne = L**d+N; f = w*N+levels(d, L, lam)[:N].sum()
        for nd in range(0, Ne//2+1):
            nu_ = Ne-nd
            if nu_ > n: continue
            M = matrix(h-d1*u*Y, U*(1-d1), nu_, nd).toarray(); M -= f*np.eye(len(M))
            for a in A: M -= d2*np.kron(np.eye(math.comb(n, nu_))-lift(np.outer(a, a), nu_).toarray(), np.eye(math.comb(n, nd))-lift(np.outer(a, a), nd).toarray())
            low = min(low, np.linalg.eigvalsh(M)[0]); cnt += 1
    ok(low > -1e-9*max(1, U), f'H - wN - E(N) >= delta1 K + delta2 sum h, L={L} U={U} u={u} w={w} lam={lam} t={t}: delta1={d1:.3f} delta2={d2:.3f}, {cnt} sectors, lowest eigenvalue {low:+.1e}')
for p in ((200., 200., 1., .1, .05), (200., 200., 1., -.12, 0.), (170., 300., 1., .03, .15), (8., 8., .5, .2, .05), (3., 5., .4, .3, .2)): inequality(2, .6, *p)
print('RESULT PASS' if not bad else f'RESULT FAIL {bad}'); print(f'peak memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == "darwin" else 1e3):.0f} MB', file=sys.stderr); sys.exit(1 if bad else 0)
