"""Set one, program 1. Lemma 3.1 for unitary bond matrices: search for a counterexample (floating point, no part of a proof).
Two copies of hard-core bosons; the bond b carries a matrix U_b in U(2) that acts on the copy index. Is the lowest
eigenvalue of K(U) ever below the one of K(1)?  Random starts, then descent: for the current ground state each U_b is replaced
by the unitary matrix that lowers the energy most (linear problem, solved by a polar decomposition).
Controls: the stored counterexamples of counterexamples.json, in which one hypothesis is dropped. They do not depend on any random start.
Each must violate the inequality by at least half of the stored value."""
import json, os, resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng = np.random.default_rng(1); t0 = time.time()
sm = sp.csr_matrix(np.array([[0, 1], [0, 0]], float)); I2 = sp.identity(2, format='csr')
s1 = sp.kron(sm, I2).tocsr(); s2 = sp.kron(I2, sm).tocsr()
def site(op, x, n): return sp.kron(sp.kron(sp.identity(4**x), op), sp.identity(4**(n-1-x))).tocsr()
def build(n, edges):
    S = [[site(s1, x, n), site(s2, x, n)] for x in range(n)]
    hop = [[[(S[x][a].T@S[y][b]).tocsr() for b in range(2)] for a in range(2)] for x, y in edges]
    num = [[S[x][a].T@S[x][a] for a in range(2)] for x in range(n)]
    return hop, sum(num[x][a] for x in range(n) for a in range(2)).tocsr(), sum(num[x][a]@num[y][a] for x, y in edges for a in range(2)).tocsr()
def energy(hop, N, NN, U, mu, w, v0=None):
    M = (-mu*N - w*NN).astype(complex)
    for h, u in zip(hop, U):
        T = sum(u[a, b]*h[a][b] for a in range(2) for b in range(2)); M = M-T-T.conj().T
    if M.shape[0] <= 300:
        e, v = np.linalg.eigh(M.toarray()); return e[0], v[:, 0]
    e, v = sla.eigsh(M, k=1, which='SA', v0=np.cos(np.arange(M.shape[0])) if v0 is None else v0, tol=1e-9); return e[0], v[:, 0]
def rand_u(): return np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
def polar(m): a, s, b = np.linalg.svd(m); return a@b
def descend(hop, N, NN, mu, w, trials):
    ref = energy(hop, N, NN, [np.eye(2)]*len(hop), mu, w)[0]; best = 1e9
    for _ in range(trials):
        U = [rand_u() for _ in hop]; v = None; last = 1e9
        for it in range(150):
            e, v = energy(hop, N, NN, U, mu, w, v)
            G = [np.array([[np.vdot(v, h[a][b]@v) for b in range(2)] for a in range(2)]) for h in hop]
            U = [polar(g.conj()+1e-3*u) for g, u in zip(G, U)]
            if last-e < 1e-10: break
            last = e
        best = min(best, e)
    return ref, best
graphs = {'edge': (2, [(0, 1)]), 'triangle': (3, [(0, 1), (1, 2), (2, 0)]), 'path3': (3, [(0, 1), (1, 2)]), 'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
          'K4': (4, [(i, j) for i in range(4) for j in range(i)]), 'star4': (4, [(0, 1), (0, 2), (0, 3)]), 'C5': (5, [(i, (i+1) % 5) for i in range(5)])}
worst = 9.; closest = 0.
for name, (n, edges) in graphs.items():
    hop, N, NN = build(n, edges)
    for mu in (0., -.7, -1.4):
        ref, best = descend(hop, N, NN, mu, 0., 12 if n < 5 else 4); worst = min(worst, best-ref); closest = max(closest, best-ref)
        print(f'{name:9s} mu={mu:5.1f}  E(K(1))={ref:11.6f}  lowest E(K(U)) found={best:11.6f}  difference={best-ref:+.1e}', flush=True)
ok = worst > -1e-7; print(f'VALUE worst {worst:.3e}')
STORED = dict(attraction_triangle=-.6728, attraction_ring4=-1.0971, potentials_bond=-.8284, repulsion_K33=-.8990, repulsion_star_weak=-.0464, repulsion_star=-.2136)
data = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'counterexamples.json')))['examples']; ok &= sorted(STORED) == sorted(x['name'] for x in data)
for x in data:
    n = x['sites']; S = [[site(s1, i, n), site(s2, i, n)] for i in range(n)]; num = [[(o.T@o).tocsr() for o in q] for q in S]; e = []
    for on in (False, True):
        M = -sum(x['mu1'][i]*num[i][0]+x['mu2'][i]*num[i][1] for i in range(n)).astype(complex)
        for (i, j), t, w, u in zip(x['bonds'], x['hopping'], x['coupling'], x['U']):
            u = np.array([[complex(*z) for z in row] for row in u]) if on else np.eye(2); u = u/max(1, np.linalg.norm(u, 2))
            T = sum(t*u[a, b]*(S[i][a].T@S[j][b]) for a in range(2) for b in range(2)); M = M-T-T.conj().T+w*(num[i][0]@num[j][0]+num[i][1]@num[j][1])
        e.append(np.linalg.eigvalsh(M.toarray())[0] if M.shape[0] <= 300 else sla.eigsh(M, k=1, which='SA', v0=np.cos(np.arange(M.shape[0])), tol=1e-10)[0][0])
    d = e[1]-e[0]; bad = d <= STORED[x['name']]/2; ok &= bad
    print(f"control {x['name']}: E(K(U))-E(K(1)) = {d:+.4f}, must be at most {STORED[x['name']]/2:+.4f}: {bad}\nVALUE {x['name']} {d:.4f}", flush=True)
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
