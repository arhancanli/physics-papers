"""Larger runs (about a minute): the same potential in both layers for 4+4 electrons at D = 8, and two Landau levels for 3+3 electrons at D = 6."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilayer import *
from math import comb
NS = int(sys.argv[1]) if len(sys.argv) > 1 else 8
D = 8; st = basis(D, 4, 0); full = basis(D, 4, 4); n = len(st); I = sp.identity(n, format='csr'); f = s111(full, D); E = {}
for a in range(D):
    for c in range(D): U = np.zeros((D, D)); U[a, c] = 1; E[a, c] = one_body(st, U, 0)
V11 = V2_torus(D, coul(0)).real; h = ham(st, pattern(st, quads(D, D)), amp(quads(D, D), D, V11, V11)); ed = np.array([E[a, c].toarray() for a in range(D) for c in range(D)])
W = np.array([weyl(D, s, t) for s in range(D) for t in range(D) if s or t])
def dis(rng):
    U = np.zeros((D, D), complex)
    for s in range(D):
        for t in range(D):
            if s or t: U += rng.normal()*np.exp(-np.pi/2/D*(min(s, D-s)**2+min(t, D-t)**2))*np.exp(2j*np.pi*rng.random())*weyl(D, s, t)
    U = U+U.conj().T; return U/np.sqrt(np.trace(U@U).real/D)
def exc(G, w): return 4-np.einsum('ma,nb,abnm->', w.conj(), w, G.reshape(D, D, D, D)).real
rng = np.random.default_rng(11); us = [dis(rng) for _ in range(NS)]; us = [one_body(st, u, 0) for u in us]
print(f'D=8, 4+4, same potential in both layers; bound for the overlap {70**-.5:.3f}; failures out of {NS}: overlap, pair weight, excitons')
for d in (1, 1.5, 2, 3):
    V = V2_torus(D, coul(d)).real; H0 = sp.kron(I, h, format='csr')+sp.kron(h, I, format='csr')
    for a in range(D):
        for c in range(D):
            B = sum(V[a, b, c, (a+b-c) % D]*E[b, (a+b-c) % D] for b in range(D)); H0 = H0+sp.kron(B, E[a, c], format='csr')
    for w in (0, .01, .05, .2):
        r = []
        for u in (us if w else us[:1]):
            H = H0+w*(sp.kron(I, u, format='csr')+sp.kron(u, I, format='csr')) if w else H0
            e, v = sla.eigsh(H, k=3, which='SA', tol=1e-11, ncv=40, v0=np.ones(n*n)); psi = v[:, np.argmin(e)]; X = psi.reshape(n, n); m = len(ed)
            Y = np.array([X @ x.T for x in ed]).reshape(m, -1); Z = np.array([x.T @ X for x in ed]).reshape(m, -1); G = Y @ Z.conj().T; n1 = Y @ X.conj().ravel(); n2 = (Z @ X.conj().ravel()).conj()
            S = [((x.ravel() @ G @ x.conj().T.ravel())-(x.ravel() @ n1)*(x.conj().T.ravel() @ n2)).real for x in W]; x0 = exc(G, np.eye(D)); r.append((abs(f@psi), max(S)/abs(min(S)), (x0-max(exc(G, x) for x in W))/x0))
        r = np.array(r); print(f'  d {d} strength {w}: failures {int((r[:, 0] < 70**-.5-1e-7).sum())}, {int((r[:, 1] > 1e-7).sum())}, {int((r[:, 2] < -1e-7).sum())}; overlap {r[:, 0].min():.3f} to {r[:, 0].max():.3f}', flush=True); guard()
D = 6; N = 2*D; Q = quads(N, D); V11 = V2_torus(D, coul(0), nl=2); cyc = np.diag(np.repeat([0., 1.], D)); ds = (1, 2, 3); am = [amp(Q, N, V11, V2_torus(D, coul(d), nl=2)) for d in ds]; lev = {d: [] for d in ds}
for K in range(D):
    s = basis(D, 3, 3, K, nl=2); p = pattern(s, Q); kin = one_body(s, cyc, 0)+one_body(s, cyc, N)
    for d, x in zip(ds, am): w = low(ham(s, p, x)+kin, 2)[0]; lev[d] += [(w[0], K), (w[1], K)]
    del p
for d in ds: lev[d].sort(); print(f'levels 0 and 1, D=6, 3+3, ratio 1, d {d}: momentum {lev[d][0][1]} (111: 3), next level +{lev[d][1][0]-lev[d][0][0]:.2e}')
print(f'peak {peak():.0f} MB')
