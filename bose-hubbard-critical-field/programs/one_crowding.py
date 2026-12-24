"""Set one, program 1. Floating point, small graphs, no part of a proof.
Graphs: ring of 4 (degree z = 2) with at most 6 bosons, cube 2x2x2 (z = 3) with at most 3; random strong and weak gauge fields A.
(1) Lemma 4.1: occupation at every site of a ground state of H_mu(A), also with site dependent potentials: <n_x> <= 1+(z+mu)/U.
(2) Theorem 2.1 with the degree z of the graph in the place of 6: H_mu(A)-E(A) >= sum_S[(U/4)n^2-C], C = z+(2z^2+z mu)/U+(U/2+z+mu)^2/U.
(3) Theorem 2.2 with z in the place of 6: the state is optimised self-consistently, the field is random.
Controls that must fail: C/4 in the place of C (stored field), and the factor 2 in the place of kappa in Theorem 2.2 for a coherent state
with alternating signs (a formula, no random numbers)."""
import os, resource, sys, time
import numpy as np
rng = np.random.default_rng(1); t0 = time.time()


def basis(n, M):
    out = []

    def rec(p, k, r):
        if k == n:
            out.append(tuple(p)); return
        for q in range(r+1):
            rec(p+[q], k+1, r-q)
    rec([], 0, M)
    return out


class Graph:
    def __init__(s, n, B, M):
        s.n, s.B, s.z = n, B, 2*len(B)//n
        s.st = np.array(basis(n, M)); ix = {tuple(c): i for i, c in enumerate(s.st)}; s.D = len(s.st)
        s.N = s.st.sum(1); s.a = []; s.h = []
        for x in range(n):                                             # a_x
            i = np.nonzero(s.st[:, x])[0]; t = s.st[i].copy(); t[:, x] -= 1
            s.a.append((np.array([ix[tuple(c)] for c in t]), i, np.sqrt(s.st[i, x])))
        for x, y in B:                                                 # a_x^* a_y
            i = np.nonzero(s.st[:, y])[0]; t = s.st[i].copy(); t[:, y] -= 1; t[:, x] += 1
            s.h.append((np.array([ix[tuple(c)] for c in t]), i, np.sqrt(s.st[i, y]*(s.st[i, x]+1.))))

    def H(s, A, U, mu):
        H = np.diag((U/2*s.st*(s.st-1.)-mu*s.st).sum(1)).astype(complex)
        for b, (r, c, v) in enumerate(s.h):
            H[r, c] -= np.exp(1j*A[b])*v; H[c, r] -= np.exp(-1j*A[b])*v
        return H

    def ev(s, p):
        return np.array([np.sum(p[r].conj()*v*p[c]) for r, c, v in s.a])

    def ground(s, H):                                                  # ground state with a definite particle number
        best = (1e9,)
        for N in range(s.N.max()+1):
            i = np.nonzero(s.N == N)[0]; w, V = np.linalg.eigh(H[np.ix_(i, i)])
            if w[0] < best[0]:
                p = np.zeros(s.D, complex); p[i] = V[:, 0]; best = (w[0], p, N)
        return best


def constants(z, U, mu):
    C = z*(1+(2*z+mu)/U)+(U/2+z+mu)**2/U
    return C, (8*C/U)**.5


ring = Graph(4, [(0, 1), (1, 2), (2, 3), (3, 0)], 6)
cube = Graph(8, [(x, x ^ (1 << k)) for x in range(8) for k in range(3) if not x >> k & 1], 3)
occ = share = 0; marg = best = 9e9; used = 0
for name, g, rep in (('ring', ring, 60), ('cube', cube, 10)):
    z = g.z
    for it in range(rep):
        U = 10**rng.uniform(-.3, 1.33)
        mu = rng.uniform(-z+.1, min(1., -z+U+1.5) if g is ring else -z+min(2., .4*U+.3))
        A = rng.uniform(-np.pi, np.pi, len(g.B))*rng.choice([.1, 1])
        E, p, N = g.ground(g.H(A, U, mu-rng.random(g.n)*rng.choice([0, 2.])))
        if N == g.N.max():
            continue
        occ = max(occ, (abs(p)**2@g.st).max()/(1+(z+mu)/U))
        HA = g.H(A, U, mu); EA, _, NA = g.ground(HA); C, n1 = constants(z, U, mu)
        for S in ([0], [0, 1], [0, 2], list(range(g.n))):
            e = np.linalg.eigvalsh(HA-np.diag((U/4*g.st[:, S]**2).sum(1)))[0]; share = max(share, (EA-e)/len(S)/C)
        E0, q, N0 = g.ground(g.H(0*A, U, mu))
        if N0 in (0, g.N.max()) or NA == g.N.max():
            continue
        used += 1; q1 = np.zeros(g.D, complex)
        for r, c, v in g.a:
            q1[r] += v*q[c]
        q1 /= np.linalg.norm(q1); phi = (q+q1)/2**.5; H0 = g.H(0*A, U, mu); m = g.ev(phi)
        assert np.ptp(m.real) < 1e-8
        m = abs(m[0]); eps = U*N0/g.n/(4*m*m*g.n); assert np.vdot(phi, H0@phi).real-E0 <= eps+1e-9
        kap = 1/(4*n1/m**2+32*z/(U*n1))
        for k0 in (kap, m*m/4, m*m/2):
            for st in range(3):
                p = rng.normal(size=g.D)+1j*rng.normal(size=g.D); p *= .5**(g.N*rng.uniform(0, 2)); p /= np.linalg.norm(p); old = 9e9
                for k in range(50):
                    v = g.ev(p); M = HA.copy(); src = np.zeros(g.n, complex); gr = 0
                    for b, (x, y) in enumerate(g.B):
                        d = v[x]-np.exp(1j*A[b])*v[y]; gr += abs(d)**2; src[x] += d; src[y] -= np.exp(-1j*A[b])*d
                    val = np.vdot(p, HA@p).real-E0+eps; marg = min(marg, (val-kap*gr)/kap)
                    if gr > 1e-6:
                        best = min(best, val/gr/kap)
                    if old-(val-k0*gr) < 1e-9:
                        break
                    old = val-k0*gr
                    for x in range(g.n):
                        r, c, vv = g.a[x]; M[r, c] -= k0*np.conj(src[x])*vv; M[c, r] -= k0*src[x]*vv
                    p = np.linalg.eigh(M)[1][:, 0]
    print(f'{name}: largest <n_x>/bound {occ:.3f}, largest used share of C {share:.3f}, smallest margin of Theorem 2.2 over kappa {marg:.2f}, cases {used}', flush=True)
# controls
A = np.array([1.1, -.4, 2.0, .3]); U, mu = 21., -1.; HA = ring.H(A, U, mu); EA = ring.ground(HA)[0]; C, _ = constants(2, U, mu)
low = np.linalg.eigvalsh(HA-np.diag((U/4*ring.st[:, [0]]**2).sum(1)))[0]; c1 = low-EA+C/4
U, mu, al = 1., -2.9, .1; E0 = cube.ground(cube.H(np.zeros(12), U, mu))[0]    # v_x = al (-1)^x on the cube, A = 0
en = 8*(3*al**2-mu*al**2+U/2*al**4); gr = 12*4*al**2; c2 = en-E0-2*gr
print(f'control 1: with C/4 the smallest eigenvalue is {c1:+.3f} (must be < 0); control 2: with the factor 2 the margin is {c2:+.4f} (must be < 0)')
for k, v in (('occupation', occ), ('share', share), ('quotient', best), ('control_C', c1), ('control_factor', c2)):
    print('VALUE', k, f'{v:.4f}')
ok = occ <= 1 and share <= 1 and marg >= 0 and used >= 15 and c1 < -.5 and c2 < -.1
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
