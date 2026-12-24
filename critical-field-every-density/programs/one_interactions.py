"""Set one, program 4. Where Lemma 3.1 fails: couplings v n_x n_y inside each copy (the examples of Section 3.2).
The bond matrix is the exchange s of the copies. On a bipartite graph the copies are renamed on one side; then the hopping is the one
of K(1), and the coupling acts between DIFFERENT copies only.
(a) one bond, attraction v = -w: exact diagonalisation of both 16 x 16 matrices, and the formula of the text.
(b) complete bipartite graph with 4+4 sites, v = infinity (no two neighbours occupied) and smaller v: lowest energy of the state
    with one copy empty against 2E.
(c) cube and 4x4 torus: the same comparison."""
import resource, sys, time
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
t0 = time.time(); ok = True
lo = np.array([[0, 1.], [0, 0]]); S = [np.kron(np.kron(np.eye(2**k), lo), np.eye(2**(3-k))) for k in range(4)]   # sites 1x,2x,1y,2y
def K(sw, w, mu):
    x, y = S[:2], S[2:]; M = -mu*sum(s.T@s for s in S)
    for a in range(2): T = x[a].T@y[1-a if sw else a]; M = M-T-T.T-w*(x[a].T@x[a])@(y[a].T@y[a])
    return np.linalg.eigvalsh(M)[0]
for w in (.1, 1., 2., 5.):
    mu = -max(1, w/2); a, b = K(False, w, mu), K(True, w, mu); f = -w/2-np.sqrt(4+w*w/4)-2*mu; ok &= abs(a) < 1e-9 and b < -1e-3 and b <= f+1e-9
    print(f'(a) one bond, attraction {w}: mu={mu}, lowest eigenvalue of K(1) {a:+.4f}, of K(s) {b:+.4f}, formula {f:+.4f}')
    if w == 1.: print(f'VALUE bond {b:.4f}')
ok &= K(True, 0., -1.) > -1e-9                      # no coupling: no violation
def lat(V, B, v):                                    # lowest energy for each particle number
    st = np.arange(2**V); n = [(st >> x) & 1 for x in range(V)]; N = sum(n); R = []; Q = []
    for x, y in B: m = st[(n[x] ^ n[y]) == 1]; R.append(m); Q.append(m ^ (1 << x) ^ (1 << y))
    H = sp.csr_matrix((-np.ones(sum(map(len, R))), (np.concatenate(R), np.concatenate(Q))), shape=(2**V,)*2); pairs = sum(n[x]*n[y] for x, y in B).astype(float); e = []
    if v < np.inf: H = (H+sp.diags(v*pairs)).tocsr()
    for k in range(V+1):
        i = np.where((N == k) & ((pairs == 0) | (v < np.inf)))[0]; h = H[i][:, i]          # all off-diagonal elements are <= 0: start from the constant vector
        e.append(np.inf if len(i) == 0 else np.linalg.eigvalsh(h.toarray())[0] if len(i) < 400 else sla.eigsh(h, k=1, which='SA', v0=np.ones(len(i)))[0][0])
    return np.array(e)
G = {'K44': (8, [(i, 4+j) for i in range(4) for j in range(4)]), 'cube': (8, [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1]),
     'torus4x4': (16, [(4*i+j, 4*((i+1) % 4)+j) for i in range(4) for j in range(4)]+[(4*i+j, 4*i+(j+1) % 4) for i in range(4) for j in range(4)])}
for name, (V, B) in G.items():
    e0 = lat(V, B, 0.); Ns = np.arange(V+1)
    for v in (2., 10., np.inf):
        ev = lat(V, B, v); d, mu = min((min(e0-m*Ns)-2*min(ev-m*Ns), m) for m in np.linspace(-4, 8, 1201))
        print(f'({"b" if name=="K44" else "c"}) {name}, repulsion {v:g}: smallest E^0(mu)-2E^v(mu) = {d:+.4f} at mu = {mu:.2f}', flush=True); print(f'VALUE {name}_{v:g} {d:.4f}')
        if v > 5: ok &= d < -.1
    if name == 'K44':
        m = 4/3; a, b = min(e0-m*Ns), 2*min(ev-m*Ns); ok &= abs(b+32/3) < 1e-9 and a <= -40/3; print(f'(b) at mu=4/3: E^0 = {a:.4f} <= -40/3, 2E^v = {b:.4f}, text -32/3'); print(f'VALUE K44_text {a:.4f}')
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
