#!/usr/bin/env python3
"""Program 1. Exact rational arithmetic, except the two parts marked (float).
 1. vectors a, b, D of Section 2: orthogonality, norms, counting, Gram matrix >= 1 (Lemma 4)
 2. chain inequality for four spins (Lemma 5), and its constant 3 is the best one
 3. constants of the theorem for some parameters
 4. (float) correlation function and current of one line (Corollary 2)
 5. (float) two carriers in a square: why the proof stops at motion on lines (Section 8)
usage: exact_checks.py [control gram|chain]"""
import sys, itertools
from fractions import Fraction as Fr
import numpy as np
CTL = sys.argv[2] if len(sys.argv) > 2 and sys.argv[1] == 'control' else ''
bad = 0
def ok(c, text):
    global bad
    print(('ok   ' if c else 'BAD  ') + text, flush=True); bad += (not c)
def dot(p, q): return sum((v*q[k] for k, v in p.items() if k in q), Fr(0))
def vectors(d, L, nu):
    cells = list(itertools.product(range(L), repeat=d)); links = []
    for x in cells:
        for j in range(d):
            if x[j]+1 < L: links.append((x, x[:j]+(x[j]+1,)+x[j+1:], j))
    a = {}; b = {}; D = []
    for x in cells:
        v = {(x, 0): Fr(1)}
        for j in range(d): v[x, j, 1] = v[x, j, -1] = Fr(1)
        a[x] = v
        for j in range(d):
            b[x, j] = {(x, j, 1): Fr(1), (x, j, -1): Fr(-1)}                    # times 1/sqrt 2
            D.append(('e', {(x, j, 1): Fr(1), (x, j, -1): Fr(1), (x, 0): Fr(-2)}))
    for (x, y, j) in links:
        l = ('l', x, j)
        a[x][l, 1] = nu; a[x][l, 2] = nu; a[y][l, 1] = -nu; a[y][l, 2] = nu
        D.append(('f', {(l, 1): Fr(1), (x, 0): -nu, (y, 0): nu})); D.append(('f', {(l, 2): Fr(1), (x, 0): -nu, (y, 0): -nu}))
    deg = {x: sum(x in l[:2] for l in links) for x in cells}
    return cells, links, a, b, D, deg
def pivots(M):
    """exact symmetric elimination; returns the pivots (all > 0: positive definite); a zero pivot is allowed only with a zero row"""
    M = [r[:] for r in M]; n = len(M); out = []
    for i in range(n):
        p = M[i][i]; out.append(p)
        if p == 0:
            if any(M[i][j] != 0 for j in range(i+1, n)): out.append(Fr(-1))
            continue
        for j in range(i+1, n):
            f = M[j][i]/p
            if f: M[j] = [s-f*t for s, t in zip(M[j], M[i])]
    return out
nu = Fr(3, 5)
for d, L in ((1, 2), (1, 3), (1, 5), (2, 2), (2, 3), (3, 2)):
    cells, links, a, b, D, deg = vectors(d, L, nu); A = [a[x] for x in cells]; B = list(b.values()); V = [v for _, v in D]
    sites = (1+2*d)*L**d + 2*len(links)
    t = all(dot(p, q) == 0 for p, q in itertools.combinations(A+B, 2)) and all(dot(p, q) == 0 for p in A+B for q in V)
    ok(t and len(A)+len(B)+len(V) == sites, f'd={d} L={L}: {len(A)} a, {len(B)} b, {len(V)} D-vectors, all required products zero, {sites} sites')
    ok(all(dot(a[x], a[x]) == 1+2*d+2*nu*nu*deg[x] for x in cells), f'd={d} L={L}: |A_x|^2 = 1+2d+2 nu^2 deg(x)')
    G = [[dot(p, q) for q in V] for p in V]; z = [{k: v for k, v in p.items() if len(k) == 2 and k[1] == 0} for p in V]
    own = [Fr(2) if s == 'e' else Fr(1) for s, _ in D]
    ok(all(G[i][j] == (own[i] if i == j else 0) + dot(z[i], z[j]) for i in range(len(V)) for j in range(len(V))), f'd={d} L={L}: Gram matrix = diag(2 or 1) + (Gram matrix of the parts on the sites (x,0)) >= 1')
    if CTL == 'gram':
        S = [[G[i][j]-(Fr(3, 2) if i == j else 0) for j in range(len(V))] for i in range(len(V))]
        if min(pivots(S)) < 0: print('REFUSED: Gram matrix >= 3/2 is false'); sys.exit(3)
def singlet(i, j, n=4):
    N = 2**n; M = [[Fr(0)]*N for _ in range(N)]
    for s in range(N):
        bi, bj = s >> i & 1, s >> j & 1
        if bi != bj: M[s][s] += Fr(1, 2); M[s ^ (1 << i) ^ (1 << j)][s] -= Fr(1, 2)
    return M
P = [singlet(0, 1), singlet(1, 2), singlet(2, 3)]; Q = singlet(0, 3)
def chain(c): return pivots([[c*sum(p[i][j] for p in P)-Q[i][j] for j in range(16)] for i in range(16)])
if CTL == 'chain':
    if min(chain(Fr(29, 10))) < 0: print('REFUSED: chain inequality with 2.9 instead of 3 is false'); sys.exit(3)
ok(min(chain(Fr(3))) >= 0, 'four spins: 3 (P12+P23+P34) - P14 >= 0 (exact elimination)')
ok(min(chain(Fr(299, 100))) < 0, 'four spins: false with 2.99, the constant 3 is the best one')
def constants(d, nu):
    g = 1+2*d+4*d*nu*nu; C = max((4*d+2)*g*g+80*d, 3*g*g/(2*nu**4)); small = nu**4 >= Fr(3, 8*d+22)
    ok(C >= 40 and C >= 6*g and (not small or C <= (4*d+11)*g*g), f'd={d} nu={nu}: Gamma={float(g):.4f} C={float(C):.1f}; (B): min(U,u) > {float(3*g*g+1):.2f} w + {float(3*C+2):.1f} (|lam|+|t|)'
       f'; Corollary 1: w <= min(U,u)/{float(6*g*g+2):.1f}, |lam|+|t| <= w/{8*d+22}')
    if small:
        w = 1/(6*g*g+2); e = w/(8*d+22); ok((4*d+2)*e < w and (3*g*g+1)*w+(3*C+2)*e < 1, f'd={d} nu={nu}: Corollary 1 implies (A) and (B)')
    return g, C
for d in (1, 2, 3):
    for v in (Fr(3, 5), Fr(1)): constants(d, v)
g, C = constants(1, Fr(3, 5)); w, U, lam, t = Fr(1), Fr(200), Fr(1, 10), Fr(1, 20)
ok(6*lam+4*t < w and (3*g*g+1)*w+(3*C+2)*(lam+t) < U, 'test point d=1, nu=3/5, U=u=200, w=1, lam=1/10, t=1/20 satisfies (A) and (B)')
ok(6*Fr(3, 25) < w and (3*g*g+1)*w+(3*C+2)*Fr(3, 25) < U, 'test point d=1, nu=3/5, U=u=200, w=1, lam=-3/25, t=0 satisfies (A) and (B)')
# 4. one line (float)
L, n, lam, A = 60, 23, 0.7, 0.4; k = np.arange(1, L+1); x = np.arange(1, L+1)
phi = np.sqrt(2/(L+1))*np.sin(np.pi*np.outer(x, k)/(L+1)); h = np.zeros((L, L)); h[x[:-1]-1, x[1:]-1] = h[x[1:]-1, x[:-1]-1] = -lam
gam = phi[:, :n] @ phi[:, :n].T
S = lambda r: n/(L+1) if r == 0 else (np.sin((2*n+1)*np.pi*r/(2*(L+1)))/np.sin(np.pi*r/(2*(L+1)))-1)/(2*(L+1))
ok(max(abs(gam[i, j]-S(i-j)+S(i+j+2)) for i in range(L) for j in range(L)) < 1e-12, '(float) L=60 n=23: density matrix of a line = S(x-y)-S(x+y)')
E = np.trace(h @ gam); ok(abs(E-np.sort(-2*lam*np.cos(np.pi*k/(L+1)))[:n].sum()) < 1e-11, '(float) energy of a line')
J = 1j*(h @ np.diag(x)-np.diag(x) @ h); ev, W = np.linalg.eigh(h); kick = np.diag(np.exp(1j*A*x)); g0 = kick @ gam @ kick.conj()
cur = lambda s: np.trace(J @ (W*np.exp(-1j*s*ev)) @ W.T @ g0 @ (W*np.exp(1j*s*ev)) @ W.T).real
ok(abs(cur(0)+E*np.sin(A)) < 1e-10, '(float) current after a kick = -E_line sin A')
ok(all(abs(cur(s)-cur(0)) <= 2*lam**2*s+1e-10 for s in np.linspace(0, 40, 81)), '(float) change of the current in time s at most 2 lam^2 s')
# 5. two carriers in an L x L square (float)
def two(L):
    N = L*L; T = np.zeros((N, N)); d1 = np.zeros((N, N))
    for i in range(N):
        for j in range(N): d1[i, j] = abs(i//L-j//L)+abs(i % L-j % L)
    T[d1 == 1] = 1.0
    from scipy.sparse import csr_matrix, kron, identity, diags
    from scipy.sparse.linalg import eigsh
    keep = np.array([i*N+j for i in range(N) for j in range(i+1, N) if d1[i, j] > 1]); pos = -np.ones(N*N, int); pos[keep] = np.arange(len(keep))
    i, j = keep//N, keep % N; r = []; c = []
    nb = [np.nonzero(T[q])[0] for q in range(N)]
    for q, (s, t) in enumerate(zip(i, j)):
        for s2, t2 in [(z, t) for z in nb[s]]+[(s, z) for z in nb[t]]:
            p = pos[min(s2, t2)*N+max(s2, t2)] if s2 != t2 else -1
            if p >= 0: r.append(p); c.append(q)
    M = csr_matrix((-np.ones(len(r)), (r, c)), shape=(len(keep),)*2)
    e = eigsh(M, k=1, which='SA', v0=np.ones(len(keep)), tol=1e-10)[0][0]; lev = np.sort(np.linalg.eigvalsh(-T)); return e, lev[0]+lev[1]
for L in (4, 6, 8, 12):
    s, p = two(L); print(f'TAB two carriers, {L} x {L}: singlet that never touches {s:.4f}, two parallel spins {p:.4f}')
    ok((s < p) == (L >= 6), f'(float) L={L}: singlet {"below" if L >= 6 else "above"} parallel')
if CTL: print('CONTROL NOT REFUSED'); sys.exit(0)
print('RESULT PASS' if not bad else f'RESULT FAIL {bad}'); sys.exit(1 if bad else 0)
