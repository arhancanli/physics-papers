# Toy model for the cluster expansion (Proposition 8.1): 2 atoms, 3 time cells each, "electron" space C^3, one Gaussian variable per cell.
# U_a = K^(1/2) exp(i a S) K^(1/2), K = P + K_Q = diag(1, e, e/2), |S| <= 1, so the bound on derivatives holds with C_1 = 1. Everything is a finite sum.
import itertools, math
import numpy as np
rng = np.random.default_rng(5); ok = True; T = 3; cells = [(j, n) for j in (0, 1) for n in range(T)]; n = len(cells)
eps = 0.05; Kh = np.sqrt(np.diag([1, eps, eps/2])); B = rng.normal(size=(3, 3)); B = B+B.T; S = B/np.abs(np.linalg.eigvalsh(B)).max(); lam, V = np.linalg.eigh(S)
g = np.array([[(1.0 if p == q else 0.45/(1+abs(p[1]-q[1]))**2)*rng.choice([-1, 1]) for q in cells] for p in cells]); G = np.triu(g)+np.triu(g, 1).T
G *= (1/64)**2/np.abs(G).sum(1).max(); k = np.abs(G).sum(1).max(); th = k**.25; eta = eps+th
adj = lambda i, j: cells[i][0] == cells[j][0] and abs(cells[i][1]-cells[j][1]) == 1
Pr = [Kh@np.outer(V[:, a], V[:, a])@Kh for a in range(3)]; P = np.diag([1., 0, 0]); KQ = Kh@Kh-P
def amp(ops):                                     # product of the matrix elements <psi, O_T ... O_1 psi> of the two atoms
    v = 1
    for j in (0, 1):
        x = np.array([1, 0, 0], complex)
        for m in range(T): x = ops[j*T+m]@x
        v = v*x[0]
    return v
def W(Vs):                                        # cells outside Vs carry P and no lines; exact Gaussian contraction inside Vs
    tot = 0
    for a in itertools.product(range(3), repeat=len(Vs)):
        l = lam[list(a)]; ops = [P]*n
        for i, q in zip(Vs, a): ops[i] = Pr[q]
        tot += amp(ops)*math.exp(-0.5*l@G[np.ix_(Vs, Vs)]@l) if Vs else amp(ops)
    return tot
subs = [tuple(i for i in range(n) if m >> i & 1) for m in range(1 << n)]; Wv = {s: W(s) for s in subs}
z = {s: sum((-1)**(len(s)-len(q))*Wv[q] for q in subs if set(q) <= set(s)) for s in subs}; zeta = {}
for s in sorted(subs[1:], key=len):               # z(S) = sum over decompositions of S into compatible polymers
    val = z[s]
    for q in subs[1:]:
        if q != s and set(q) < set(s) and s[0] in q:
            rest = tuple(i for i in s if i not in q)
            if not any(adj(i, j) for i in q for j in rest): val -= zeta[q]*z[rest]
    zeta[s] = val
def direct(Y, order=5):                           # zeta(Y) from its definition: line numbers n_e and sets Q with connected graph
    E = [(i, j) for a, i in enumerate(Y) for j in Y[a:]]; tot = 0
    for N in range(order+1):
        for c in itertools.combinations_with_replacement(range(len(E)), N):
            ne = [c.count(e) for e in range(len(E))]; dg = {i: 0 for i in Y}; par = {i: i for i in Y}; w = 1.
            def f(i):
                while par[i] != i: i = par[i]
                return i
            for (i, j), m in zip(E, ne):
                if m: dg[i] += m; dg[j] += m; w *= (G[i, j]*(.5 if i == j else 1))**m/math.factorial(m); par[f(i)] = f(j)
            for i in Y:
                for j in Y:
                    if adj(i, j): par[f(i)] = f(j)
            if len({f(i) for i in Y}) > 1: continue
            ops = [P]*n
            for i in Y: ops[i] = Kh@np.linalg.matrix_power(1j*S, dg[i])@Kh if dg[i] else KQ
            tot += w*amp(ops)
    return tot
dev = max(abs(direct(Y)-zeta[Y]) for Y in subs[1:] if len(Y) <= 3); ok &= dev < 1e-14
print(f'cells {n}, k = {k:.3e}, eta = {eta:.3f}; activities from the definition against the exact ones, |Y| <= 3: largest difference {dev:.1e}')
def trees(m):
    if m == 1: return [[]]
    if m == 2: return [[(0, 1)]]
    out = []
    for p in itertools.product(range(m), repeat=m-2):
        deg = [1+p.count(i) for i in range(m)]; e = []
        for a in p:
            b = deg.index(1); e.append((b, a)); deg[b] -= 1; deg[a] -= 1
        b = [i for i in range(m) if deg[i] == 1]; e.append(tuple(b)); out.append(e)
    return out
TR = {m: trees(m) for m in range(1, n+1)}; worst = 0
J = np.array([[(1. if adj(i, j) else 0.)+4*k**-.5*abs(G[i, j]) for j in range(n)] for i in range(n)]); np.fill_diagonal(J, 0); ok &= J.sum(1).max() <= 3
for Y in subs[1:]:
    m = len(Y); s = 0
    for t in TR[m]:
        deg = [0]*m; p = 1.
        for a, b in t: p *= J[Y[a], Y[b]]; deg[a] += 1; deg[b] += 1
        s += p*math.prod(2**d*math.sqrt(math.factorial(d)) for d in deg)
    worst = max(worst, abs(zeta[Y])/((2*eta)**m*s))
ok &= worst <= 1; print(f'tree bound |zeta(Y)| <= (2 eta)^|Y| sum over trees: largest quotient over all {len(subs)-1} sets Y = {worst:.3e} (must be <= 1)')
Phi = {s: sum((-1)**(len(s)-len(q))*np.log(Wv[q]+0j) for q in subs if set(q) <= set(s)) for s in subs}
kp = max(sum(len(s)*abs(Phi[s]) for s in subs if i in s) for i in range(n)); full = tuple(range(n)); ok &= kp <= 1
print(f'log Z = {np.log(Wv[full]+0j):.12f}, sum of cluster functions = {sum(Phi.values()):.12f}; sup over cells of sum |X||Phi(X)| = {kp:.3e} (must be <= 1)')
for m in range(2, 8):                             # the counting step: (1/(m-1)!) sum over trees prod 2^d (d!)^1/2 <= 32^(m-1)
    q = sum(math.prod(2**d*math.sqrt(math.factorial(d)) for d in [sum(i in e for e in t) for i in range(m)]) for t in trees(m))/math.factorial(m-1)
    ok &= q <= 32**(m-1); print(f'trees with {m} vertices: {q:12.2f} <= 32^{m-1} = {32**(m-1)}')
print('RESULT ok' if ok else 'RESULT fail')
