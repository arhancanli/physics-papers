# Test of the algebra (Section 3 of the paper): a 5-level "atom" on a ring, all operators as matrices.  Checks: V_{n,l} symmetric for l = 0, 1; residual = products beyond the orders kept; true evolution within the bound.
import numpy as np, sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
rng = np.random.default_rng(3); J = 9; js = np.arange(-J, J+1); nR = 2*J+1; ne = 5
k = 1.0; M = 400.; om = 0.35; eps = 0.03
P = np.diag(js*k).astype(complex); K = P@P/(2*M); hc = np.diag([0, 1.6, 1.9, 2.3, 3.0]); e = np.diag(hc)
sh = np.diag(np.ones(nR-1), 1).astype(complex)       # e^{-ikR} up to the edge of the ladder
def herm(): a = rng.normal(size=(ne, ne))+1j*rng.normal(size=(ne, ne)); return a/np.linalg.norm(a, 2)
D1, D2, D3, Q = herm(), herm(), herm(), herm(); Q = (Q+Q.conj().T)/2
D1 = D1-np.diag([D1[0, 0]]+[0]*4)
def osc(D, X): return {1: np.kron(D, X)/2, -1: np.kron(D, X).conj().T/2}       # e^{-iwt} part and its adjoint
f1 = (sh+0.4*sh.T); W1 = osc(eps*D1, f1); w2 = osc(eps**2*D2, sh); w4 = {0: eps**4*np.kron(Q, (sh+sh.T)/2+np.eye(nR))}
g3 = (P@sh+sh@P)/(2*M); wP = osc(eps**2*D3*20, g3)
u = np.zeros((ne, 1)); u[0] = 1; U = np.kron(u, np.eye(nR)); Pperp = np.kron(np.eye(ne)-u@u.T, np.eye(nR))
def mul(A, B): 
    C = {}
    for a, x in A.items():
        for b, y in B.items(): C[a+b] = C.get(a+b, 0)+x@y
    return C
def add(*L):
    C = {}
    for c, A in L:
        for a, x in A.items(): C[a] = C.get(a, 0)+c*x
    return C
def adj(A): return {-a: x.conj().T for a, x in A.items()}
KK = np.kron(np.eye(ne), K); com = lambda T: {m: KK@x-x@K for m, x in T.items()}
def build(N, N1):
    T = [{0: U}]+[None]*N; T1 = [{}]+[None]*N1; V = [None]*(N+1); X1 = [None]*(N+1); her = []
    for l in (0, 1):
        L = T if l == 0 else T1
        for n in range(1, (N if l == 0 else N1)+1):
            S = [(1, mul(W1, L[n-1]))]
            if n >= 2: S.append((1, mul(w2, L[n-2])))
            if n >= 4: S.append((1, mul(w4, L[n-4])))
            if l == 0: S += [(-1, mul(T[n-j], V[j])) for j in range(2, n)]
            else:
                S.append((1, com(T[n])))
                if n >= 2: S.append((1, mul(wP, T[n-2])))
                S += [(-1, mul(T1[n-j], V[j])) for j in range(2, n)]+[(-1, mul(T[n-j], X1[j])) for j in range(1, n)]
            Y = add(*S); v = {0: U.T@Y.get(0, 0*U)}
            if l == 0: V[n] = v; tau = -.5*add(*[(1, mul(adj(T[j]), T[n-j])) for j in range(1, n)], (0, {0: K})).get(0, 0*K)
            else: X1[n] = v; tau = -.5*add(*[(1, mul(adj(T[j]), T1[n-j])) for j in range(1, n)], *[(1, mul(adj(T1[j]), T[n-j])) for j in range(1, n)], (0, {0: K})).get(0, 0*K)
            her.append((l, n, np.linalg.norm(v[0]-v[0].conj().T, 2), np.linalg.norm(v[0], 2)))
            R = {}
            for m, y in Y.items():
                den = m*om-np.repeat(e, nR); den[:nR] = 1 if m == 0 else m*om
                x = y/den[:, None]
                if m == 0: x = Pperp@x+U@tau
                R[m] = x
            L[n] = R
    return T, T1, V, X1, her
def ev(A, t): return sum(np.exp(-1j*m*om*t)*x for m, x in A.items())
Hf = lambda t: KK+np.kron(hc, np.eye(nR))+ev(W1, t)+ev(w2, t)+ev(w4, t)+ev(wP, t)
# operators are exact only away from the ends of the ladder: test on states with |j| <= 1 
sel = [i for i, j in enumerate(js) if abs(j) <= 1]
for N, N1 in ((2, 1), (3, 2), (4, 2), (5, 3)):
    T, T1, V, X1, her = build(N, N1)
    Tt = add(*[(1, x) for x in T], *[(1, x) for x in T1 if x]); h = K+sum(v[0] for v in V[2:] if v)+sum(v[0] for v in X1[1:] if v)
    mid = [i for i, j in enumerate(js) if abs(j) <= 2]
    sym = max(np.linalg.norm(( (V[n][0] if l == 0 else X1[n][0]) - (V[n][0] if l == 0 else X1[n][0]).conj().T)[np.ix_(mid, mid)])/max(b, 1e-30) for l, n, a, b in her if b > 1e-15)
    r = 0
    for t in np.linspace(0, 17, 7): 
        A = ev(Tt, t); dA = sum(m*om*np.exp(-1j*m*om*t)*x for m, x in Tt.items()); Rr = dA-Hf(t)@A+A@h; r = max(r, np.linalg.norm(Rr[:, sel], 2))
    # direct evolution
    psi = np.zeros(nR, complex); psi[sel] = [.5, .7, .5]; psi /= np.linalg.norm(psi); Ti = 300.; ns = 30000; dt = Ti/ns
    w, Z = np.linalg.eigh((h+h.conj().T)/2); a0 = ev(Tt, 0)@psi; y = a0.copy()
    for i in range(ns):       # midpoint exponential by Taylor
        A = -1j*dt*Hf((i+.5)*dt); z = y; 
        for c in range(1, 6): z = A@z/c; y = y+z
    ph = Z@(np.exp(-1j*w*Ti)*(Z.conj().T@psi)); err = np.linalg.norm(y-ev(Tt, Ti)@ph)
    print('N=%d N1=%d  asymmetry of V (relative) %.1e   residual/atomic time %.2e   true error at t=300: %.2e  (300 x residual %.2e)' % (N, N1, sym, r, err, 300*r))
print('RESULT toy done')
