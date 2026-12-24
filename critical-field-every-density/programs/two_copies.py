"""Set two, program 1 (written separately from set one, without looking at it). Lemma 3.1: two copies, any 2x2 bond matrices.
Search for a counterexample on six graphs with random potentials mu_x that are the same in both copies.  Starts: unitary, singular
and rank-one contractions; then a see-saw: the optimal contraction for the current ground state.  Traces on graphs with 3 and 4 sites.
Controls that must fail, without random starts: the six stored counterexamples of counterexamples.json, evaluated with the functions below;
each must violate the inequality by at least half of the stored value.
Floating point, no part of a proof."""
import json, os, resource, sys, time
import numpy as np, scipy.linalg, scipy.sparse as sp, scipy.sparse.linalg as sla
rng = np.random.default_rng(1); t0 = time.time()
def ops(n):
    lo = sp.csr_matrix(np.array([[0, 1.], [0, 0]]))
    return [sp.kron(sp.kron(sp.identity(2**k, format='csr'), lo), sp.identity(2**(n-k-1), format='csr'), format='csr') for k in range(n)]
def setup(V, bonds):
    S = ops(2*V); s = lambda a, x: S[2*x+a]
    H = [[[(s(a, x).T@s(c, y)).tocsr() for c in (0, 1)] for a in (0, 1)] for x, y in bonds]
    N = [[(s(a, x).T@s(a, x)).diagonal() for x in range(V)] for a in (0, 1)]
    return H, N[0], N[1]
def K(H, D, U):
    A = sp.csr_matrix(D.shape*2, dtype=complex)
    for b in range(len(H)):
        for a in (0, 1):
            for c in (0, 1): A = A+U[b][a, c]*H[b][a][c]
    A = A+A.conj().T; A.data *= -1
    return (A+sp.diags(D)).tocsr()
def contr(kind):
    G = rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)); u, s, v = np.linalg.svd(G)
    if kind == 0: return u@v
    if kind == 1: return u@np.diag(rng.random(2))@v
    if kind == 2: return u@np.diag([1, 0])@v
    return u@np.diag([1, rng.random()])@v
def low(A):
    if A.shape[0] <= 300:
        w, v = scipy.linalg.eigh(A.toarray(), driver="ev"); return w[0], v[:, 0]   # QR; divide and conquer failed once on a degenerate matrix
    w, v = sla.eigsh(A, k=1, which='SA', tol=1e-10, ncv=20, v0=1+np.sin(1.+np.arange(A.shape[0]))); return w[0], v[:, 0]
def best(H, psi):
    out = []
    for h in H:
        cc = np.array([[np.vdot(psi, h[a][c]@psi) for c in (0, 1)] for a in (0, 1)]); u, s, v = np.linalg.svd(cc.conj()); out.append(u@v)
    return out
C = lambda n: [(i, (i+1) % n) for i in range(n)]
G = {'C3': (3, C(3)), 'C4': (4, C(4)), 'K4': (4, [(i, j) for i in range(4) for j in range(i)]), 'C5': (5, C(5)), 'C6': (6, C(6)),
     'prism': (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3), (0, 3), (1, 4), (2, 5)])}
one = np.eye(2); worst = 9; trace = 0
for name, (V, B) in G.items():
    H, N, M = setup(V, B); mn = 9
    for r in range(8 if V >= 6 else 25):
        mu = rng.normal(size=V)*rng.choice([0, 1, 3]); D = -sum(mu[x]*(N[x]+M[x]) for x in range(V)); e0 = low(K(H, D, [one]*len(B)))[0]; U = [contr(r % 4) for _ in B]
        for it in range(25):
            e, psi = low(K(H, D, U)); mn = min(mn, e-e0); Un = best(H, psi); U = [0.5*(x+y) for x, y in zip(U, Un)] if it % 2 else Un
        if V <= 4:
            w1 = np.linalg.eigvalsh(K(H, D, [one]*len(B)).toarray())
            for be in (.3, 1, 3, 8):
                w = np.linalg.eigvalsh(K(H, D, [contr(rng.integers(4)) for _ in B]).toarray()); trace = max(trace, np.exp(-be*(w-w1[0])).sum()/np.exp(-be*(w1-w1[0])).sum())
    worst = min(worst, mn)
    print(f'{name:6s} smallest E(K(U))-E(K(1)) = {mn:+.2e}; largest trace ratio so far {trace:.6f}', flush=True)
print(f'VALUE worst {worst:.3e}\nVALUE trace {trace:.4f}')
ok = worst > -1e-7 and trace <= 1+1e-9
LIMIT = {'attraction_triangle': .3364, 'attraction_ring4': .5485, 'potentials_bond': .4142, 'repulsion_K33': .4495, 'repulsion_star_weak': .0232, 'repulsion_star': .1068}; seen = set()
with open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'counterexamples.json')) as f: stored = json.load(f)['examples']
for c in stored:
    H, N, M = setup(c['sites'], c['bonds']); w = c['coupling']; seen.add(c['name'])
    D = sum(w[k]*(N[x]*N[y]+M[x]*M[y]) for k, (x, y) in enumerate(c['bonds']))-sum(c['mu1'][x]*N[x]+c['mu2'][x]*M[x] for x in range(c['sites']))
    mats = [np.array(u)[..., 0]+1j*np.array(u)[..., 1] for u in c['U']]; mats = [t*u/max(1, np.linalg.svd(u)[1][0]) for t, u in zip(c['hopping'], mats)]
    low1 = lambda A: np.linalg.eigvalsh(A.toarray())[0] if A.shape[0] <= 300 else sla.eigsh(A, k=1, which='SA', tol=1e-10, v0=1+np.sin(1.+np.arange(A.shape[0])))[0][0]
    d = low1(K(H, D, mats))-low1(K(H, D, [t*one for t in c['hopping']])); good = d <= -LIMIT[c['name']]; ok &= good
    print(f"control {c['name']}: {d:+.4f} (limit {-LIMIT[c['name']]:+.4f}) {'violated, as it must be' if good else 'NOT violated'}\nVALUE {c['name']} {d:.4f}", flush=True)
ok &= seen == set(LIMIT)
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
