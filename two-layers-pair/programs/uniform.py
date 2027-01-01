"""Theorem 5: floating-point checks of its steps (the theorem itself is proved by hand).
(1) |A|_4 <= 2^d |A|_2 for operators on qubits with Pauli words of length <= d, normalised trace.
(2) rings of 3 and 4 rungs: the identity for the trial state g(X-Y) P_X M M* P_Y, the gain (J/4V) g(0)^2, the cost, the decay b_D."""
import sys, itertools, numpy as np
rng = np.random.default_rng(2); ok = True
PA = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
def word(w):
    m = np.eye(1)
    for k in w: m = np.kron(m, PA[k])
    return m
n4 = lambda A: (np.trace(A.conj().T@A@A.conj().T@A).real/len(A))**.25
n2 = lambda A: (np.trace(A.conj().T@A).real/len(A))**.5
worst = {}
for d in (1, 2, 3, 4):
    W = [word(w) for w in itertools.product(range(4), repeat=4) if sum(k > 0 for k in w) == d]; r = 0
    for _ in range(60): c = (rng.normal(size=len(W))+1j*rng.normal(size=len(W)))*(rng.random(len(W)) < rng.random()**2); A = sum(a*w for a, w in zip(c, W)); r = max(r, n4(A)/n2(A) if np.abs(c).max() > 0 else 0)
    worst[d] = r/2**d; ok &= r <= 2**d
bell = sum(word((k, k)) for k in (1, 2, 3)); ok &= 1.1**2 < n4(bell)/n2(bell) <= 4
print('|A|_4 / (2^d |A|_2), largest:', ', '.join('d = %d: %.2f' % x for x in worst.items()), '| control, 1.1^d instead of 2^d:', 'refused' if n4(bell)/n2(bell) > 1.21 else 'BLIND')
def ring(V, J, t=1.):
    st = [s for s in itertools.product((0, 1, 2), repeat=V) if sum(a > 0 for a in s) >= V-1]; ix = {s: i for i, s in enumerate(st)}; D = len(st); full = [i for i, s in enumerate(st) if 0 not in s]; hole = [i for i, s in enumerate(st) if 0 in s]
    def op(f):
        M = np.zeros((D, D), complex)
        for s in st:
            for d, x in f(s): M[ix[d], ix[s]] += x
        return M
    def hop(s):
        for x in range(V):
            for y in ((x+1) % V, (x-1) % V):
                if s[y] and not s[x]:
                    d = list(s); d[x], d[y] = s[y], 0; lo, hi = sorted((x, y)); yield tuple(d), -t*(-1)**sum(1 for m in range(lo+1, hi) if s[m])
    def spin(x, k):
        def f(s):
            if s[x]:
                for r in (1, 2):
                    if PA[k][r-1, s[x]-1]: yield s[:x]+(r,)+s[x+1:], PA[k][r-1, s[x]-1]/2
        return f
    h = op(hop); O = [np.sqrt(J)*op(spin(x, k)) for x in range(V) for k in (1, 2, 3)]+[np.sqrt(J)/2*op(lambda s, x=x: [(s, 1.)] if s[x] else []) for x in range(V)]
    hh = h[np.ix_(hole, hole)]; Oh = [o[np.ix_(hole, hole)] for o in O]; Of = [o[np.ix_(full, full)] for o in O]; a, b = len(hole), len(full); E0 = -J*V
    HM = np.kron(hh, np.eye(b))-sum(np.kron(p, q.T) for p, q in zip(Oh, Of)); tr = np.zeros((a, a))      # layer 2 is full: no hopping there
    def shift(s):                     # translation by one site with the sign of the electrons
        return s[-1:]+s[:-1], (-1)**((sum(x > 0 for x in s)-1)*(s[-1] > 0))
    U = np.zeros((D, D))
    for s in st: d, x = shift(s); U[ix[d], ix[s]] = x
    Tr = np.kron(U[np.ix_(hole, hole)], U[np.ix_(full, full)]); assert np.allclose(Tr@HM, HM@Tr)
    e, v = np.linalg.eigh(HM); E1 = e[0]; k = e < E1+1e-9; G = v[:, k]; w, z = np.linalg.eig(G.conj().T@Tr@G); M = (G@z[:, 0]).reshape(a, b); M /= np.linalg.norm(M)/np.sqrt(2.**V); tau = lambda A: np.trace(A)/2.**V
    pos = np.array([st[i].index(0) for i in hole]); mx = [M*(pos == x)[:, None] for x in range(V)]; eq = max(abs(tau(m.conj().T@m)-1/V) for m in mx)
    H = lambda A: hh@A+A@hh-sum(o@A@o for o in Oh); Q = M@M.conj().T; Ds = [p@M-M@q for p, q in zip(Oh, Of)]; lam = .7; c = np.array([1+lam]+[lam/V]*(V-1))/(1+lam+lam*(V-1)/V)
    gg = np.array([sum(c[q]*np.cos(2*np.pi*q*r/V) for q in range(V)) for r in range(V)]); g = np.array([[gg[(x-y) % V] for y in pos] for x in pos]); Ps = g*Q; cq = np.fft.fft(gg**2).real/V
    left = tau(Ps.conj().T@(H(Ps)-(2*E1-E0)*Ps)).real; gain = sum(cq[q]*sum(tau(X.conj().T@X).real for X in [d.conj().T@(np.exp(2j*np.pi*q*pos/V)[:, None]*M) for d in Ds]) for q in range(V)); K = tau(Ps.conj().T@H(Ps)).real-tau((g*g*Q).conj().T@H(Q)).real
    nu = [sum(tau(X.conj().T@X).real for X in [mx[x]@mx[(x+r) % V].conj().T for x in range(V)]) for r in range(V)]; cost = 2*t*sum((gg[r]-gg[(r+1) % V])**2 for r in range(V))*max(nu); m4 = max(tau(m.conj().T@m@m.conj().T@m).real for m in mx)
    t1 = abs(left+gain-K) < 1e-9 and eq < 1e-9; t2 = gain >= J/(4*V)*gg[0]**2-1e-12 and K <= cost+1e-12 and max(nu) <= V*m4+1e-12
    print(f'ring of {V} rungs, J/t = {J}: identity {abs(left+gain-K):.1e}, gain {gain:.3f} >= {J/(4*V)*gg[0]**2:.3f}, cost {K:.3f} <= {cost:.3f}, control (gain left out): {abs(left-K):.3f}'); return t1 and t2 and abs(left-K) > 1e-3
for V, J in ((3, .5), (4, .5), (4, 2.)): ok &= ring(V, J)
print('STEPS OF THEOREM 5', 'CONFIRMED' if ok else 'NOT CONFIRMED'); sys.exit(not ok)
