"""Set one, program 2 (own construction with dense matrices from bit operations). Floating point, no part of a proof.
(1) Lemma 3.1: Tr exp(-beta K(U)) <= Tr exp(-beta K(1)) for random contractions U_b and potentials mu_x that depend on the site. (Controls: counterexamples.json.)
(2) The identity for the state w x phi in the proof of Theorem 2.1, and the operator inequality behind it.
(3) Theorem 2.1 with the exact m and the exact excess eps of the reference state, for states w chosen by an iteration that makes
    the margin small.  Control, without random starts: with 10 m in the place of m it fails for A = 0, mu = 0 and the
    product state with v_x = (-1)^x/2 on the ring with four sites."""
import resource, sys, time
import numpy as np, scipy.sparse as sp
rng = np.random.default_rng(7); t0 = time.time()
def low(n):
    D = 1 << n; S = []
    for x in range(n):
        M = np.zeros((D, D))
        for c in range(D):
            if c >> x & 1: M[c ^ (1 << x), c] = 1
        S.append(M)
    return S
def lmin(M): return np.linalg.eigvalsh(M)[0]
worst = -9.
graphs = {'C3': (3, [(0, 1), (1, 2), (2, 0)]), 'C4': (4, [(0, 1), (1, 2), (2, 3), (3, 0)]), 'K4': (4, [(i, j) for j in range(4) for i in range(j)]), 'triangle with a tail': (4, [(0, 1), (1, 2), (2, 0), (2, 3)])}
for name, (n, E) in graphs.items():
    S = low(n); D = 1 << n; I = np.eye(D); A1 = [np.kron(s, I) for s in S]; A2 = [np.kron(I, s) for s in S]; C = [A1, A2]
    num = [a.T@a+b.T@b for a, b in zip(A1, A2)]
    hop = [[[C[a][x].T@C[c][y] for c in range(2)] for a in range(2)] for x, y in E]
    for trial in range(14):
        mu = rng.normal(size=n)*(trial % 3); beta = [0.3, 1, 3, 9][trial % 4]
        def K(U):
            M = -sum(mu[x]*num[x] for x in range(n)).astype(complex)
            for h, u in zip(hop, U):
                T = sum(u[a, c]*h[a][c] for a in range(2) for c in range(2)); M -= T+T.conj().T
            return M
        U = []
        for _ in E:
            q = np.linalg.svd(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]
            if trial % 3 == 1: q = q@np.diag(rng.uniform(size=2))
            if trial % 3 == 2: q = np.array([[1, .3*rng.normal()], [.3*rng.normal(), 1]], complex); q = q/np.linalg.norm(q, 2)
            U.append(q)
        w0 = np.linalg.eigvalsh(K([np.eye(2)]*len(E))); w = np.linalg.eigvalsh(K(U))
        worst = max(worst, np.log(np.exp(-beta*(w-w0[0])).sum()/np.exp(-beta*(w0-w0[0])).sum()))
    print(f'(1) {name}: largest log(Tr exp(-beta K(U)) / Tr exp(-beta K(1))) so far {worst:+.4f}', flush=True)
del S, I, A1, A2, C, num, hop
def torus(L):
    idx = lambda i, j: (i % L)*L+j % L
    return L*L, [(idx(i, j), idx(i+1, j)) for i in range(L) for j in range(L)]+[(idx(i, j), idx(i, j+1)) for i in range(L) for j in range(L)]
mn = 9; mn1 = 9; idm = 0; c10 = None
for name, (n, E) in {'C5': (5, [(i, (i+1) % 5) for i in range(5)]), 'C4': graphs['C4'], '3x3 torus': torus(3)}.items():
    S = low(n); D = 1 << n; Nn = sum(s.T@s for s in S); H0 = -sum(S[x].T@S[y]+S[y].T@S[x] for x, y in E)
    for mu in (0., -.8, -1.7, 1.1):
        Hm = H0-mu*Nn; w, V = np.linalg.eigh(Hm+1e-7*Nn); psi = V[:, 0]; E0 = psi@Hm@psi
        S0 = sum(S)/np.sqrt(n); p1 = S0@psi; a0 = p1@p1
        if a0 < 1e-9: continue
        phi = (psi+p1/np.sqrt(a0))/np.sqrt(2); m = phi@S[0]@phi; eps = phi@Hm@phi-E0; tb = [phi@(S[x].T@S[y]+S[y].T@S[x])@phi for x, y in E]
        assert abs(m-.5*np.sqrt(a0/n)) < 1e-9 and max(abs(phi@s@phi-m) for s in S) < 1e-9
        if name == 'C4' and mu == 0:
            w = np.ones(1)
            for x in range(n): w = np.kron(np.array([1, (-1)**x])/np.sqrt(2), w)       # site x is bit x
            v = np.array([w@s@w for s in S]); assert max(abs(v-.5*(-1.)**np.arange(n))) < 1e-12
            c10 = w@Hm@w-E0+eps-(100*m*m/2)*sum((v[x]-v[y])**2 for x, y in E)
        for tr in range(6 if n < 9 else 3):
            A = rng.uniform(-np.pi, np.pi, size=len(E))*[0.2, 1, 1][tr % 3]; HA = sp.csr_matrix(-mu*Nn+0j); Dop = []; Top = []
            for (x, y), a in zip(E, A):
                T = sp.csr_matrix(np.exp(1j*a)*(S[x].T@S[y])); T = T+T.conj().T; HA = HA-T; Top.append(T); Dop.append(sp.csr_matrix(S[x]-np.exp(1j*a)*S[y]))
            be = (rng.normal(size=len(E))+1j*rng.normal(size=len(E)))*.4
            for it in range(12):
                be = be/np.maximum(1, abs(be)*(1+1e-14)); c = np.sqrt(np.clip(1-abs(be)**2, 0, None)); M = HA+sum((1-c[b])*tb[b] for b in range(len(E)))*sp.identity(D)
                for b in range(len(E)): X = np.conj(be[b])*Dop[b]; M = M-m*(X+X.conj().T)+(1-c[b])*Top[b]
                w, V = np.linalg.eigh(M.toarray()); v = V[:, 0]; mn1 = min(mn1, w[0]-E0+eps)
                dv = np.array([np.vdot(v, d@v) for d in Dop]); g = (m*m/2)*(abs(dv)**2).sum(); lhs = np.vdot(v, HA@v).real-E0+eps-g
                mn = min(mn, lhs); be = m/2*dv*[1, 3, 8][tr % 3]
            if n <= 4 and tr < 2:
                w4 = rng.normal(size=D)+1j*rng.normal(size=D); w4 /= np.linalg.norm(w4); I = np.eye(D); C = [[np.kron(s, I) for s in S], [np.kron(I, s) for s in S]]
                K = -mu*(np.kron(Nn, I)+np.kron(I, Nn))+0j; be = be/np.maximum(1, abs(be)*1.01); c = np.sqrt(1-abs(be)**2)
                for b, (x, y) in enumerate(E):
                    u = np.array([[c[b]*np.exp(1j*A[b]), be[b]], [-np.conj(be[b])*np.exp(1j*A[b]), c[b]]])
                    T = sum(u[a, d]*C[a][x].T@C[d][y] for a in range(2) for d in range(2)); K -= T+T.conj().T
                Psi = np.kron(w4, phi); l = np.vdot(Psi, K@Psi).real
                r = np.vdot(w4, HA@w4).real+phi@Hm@phi+sum((1-c[b])*(np.vdot(w4, Top[b]@w4).real+tb[b])-2*m*(np.conj(be[b])*np.vdot(w4, Dop[b]@w4)).real for b in range(len(E)))
                idm = max(idm, abs(l-r))
    print(f'(2),(3) {name}: smallest margin of (2) {mn1:.4e}, of (3) {mn:.4e}, error of the identity {idm:.1e}', flush=True)
print(f'control of (3), 10 m in the place of m, alternating product state on C4: margin {c10:+.3f} (must be negative)')
print(f'VALUE logratio {worst:.4f}\nVALUE identity {idm:.2e}\nVALUE margin {mn:.4f}\nVALUE margin_op {mn1:.4f}\nVALUE control_10m {c10:.4f}')
ok = worst <= 1e-9 and min(mn, mn1) > -1e-9 and idm < 1e-9 and c10 < -.01
print('RESULT', 'PASS' if ok else 'FAIL', f'seconds {time.time()-t0:.0f} MB {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f}'); sys.exit(not ok)
