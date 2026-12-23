# Program 1.  Particles a (spin up) and holes h (of spin down), occupation-number states as bit strings, bands from the twisted real-space sum
# P^t(x,y) = sum_m e^{i t m} P(x, y+Lm).  K = sum_x w_x (N_x - 1)^2 with N_x = n_a(u_x) + n_h(v_x).  Shares only inputs.py with electrons.py.
# usage: holes.py twist MODEL L | graph COUNT SEED | random M N COUNT SEED | near MODEL COUNT SEED | rank_two
import sys, itertools, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from inputs import *
_T = {}
show = lambda x: f'{round(float(x), 6)+0:.6f}'
leave = lambda bad: sys.exit(int(bool(bad)))
def transfer(M, n):                        # matrices of a_i^+ a_j on the n-particle bit strings
    if (M, n) in _T: return _T[M, n]
    S = [b for b in range(1 << M) if bin(b).count('1') == n]; ix = {b: q for q, b in enumerate(S)}; T = np.zeros((M, M, len(S), len(S)))
    for q, b in enumerate(S):
        for j in range(M):
            if b >> j & 1:
                c = b ^ (1 << j); s = bin(b & ((1 << j)-1)).count('1')
                for i in range(M):
                    if not c >> i & 1: T[i, j, ix[c | 1 << i], q] = (-1)**(s + bin(c & ((1 << i)-1)).count('1'))
    _T[M, n] = T; return T
def occupation(U, n): return np.einsum('xi,xj,ijab->xab', U, U.conj(), transfer(U.shape[1], n), optimize=True)   # rows u_x
def levels(U, V, w, n, k=3):               # lowest levels of sum w (N-1)^2 with n particles a and M-n holes; literal squares
    M = U.shape[1]; A, H = occupation(U, n), occupation(V, M-n).transpose(0, 2, 1); a, b = A.shape[1], H.shape[1]; w = np.asarray(w, float)
    if a*b <= 1000:
        K = np.zeros((a*b, a*b), complex)   # one site after the other, to save memory
        for x in range(len(w)): X = np.kron(A[x], np.eye(b)) + np.kron(np.eye(a), H[x].T) - np.eye(a*b); K += w[x]*X@X
        return np.linalg.eigvalsh(K)
    def f(v):
        p = v.reshape(1, a, b); q = A@p + p@H - p; q = A@q + q@H - q; return np.tensordot(w, q, 1).ravel()
    e = eigsh(LinearOperator((a*b,)*2, matvec=f, dtype=complex), k=k, which='SA', tol=1e-11, ncv=40, v0=np.random.default_rng(0).normal(size=a*b)+0j)
    return np.sort(e[0])
def kernel(name, N=64):                    # infinite-volume projection P(R; alpha, beta), |R_i| <= N/2, by a discrete Fourier sum
    d, g = bloch(name); K = [np.array(j)*2*pi/N for j in itertools.product(range(N), repeat=d)]; G = np.array([np.outer(g(k), g(k).conj()) for k in K])
    s = G.shape[1]; return d, s, np.fft.ifftn(G.reshape((N,)*d + (s, s)), axes=range(d))
def twisted(ker, L, t):                    # P^t on the torus, by summing over images
    d, s, P = ker; N = P.shape[0]; r = N//2 - 1 if d == 1 else 2; cells = list(itertools.product(range(L), repeat=d)); Q = np.zeros((len(cells)*s,)*2, complex)
    for p, x in enumerate(cells):
        for q, y in enumerate(cells):
            for R in itertools.product(*[[z for z in range(-r, r+1) if (z - x[i] + y[i]) % L == 0] for i in range(d)]):   # R = x - y - Lm
                m = [(x[i]-y[i]-R[i])//L for i in range(d)]; Q[p*s:p*s+s, q*s:q*s+s] += np.exp(1j*np.dot(t, m))*P[tuple(z % N for z in R)]
    return Q
def site_modes(Q):                         # rows: coordinates of the normalised P delta_x in an orthonormal basis of Ran P
    e, B = np.linalg.eigh(Q); assert np.minimum(abs(e), abs(e-1)).max() < 1e-9
    B = B[:, e > .5]; U = (B.conj().T@Q).T; p = np.linalg.norm(U, axis=1)**2; return U/np.sqrt(p)[:, None], p
def twist(name, L):
    ker = kernel(name); d, s = ker[:2]; bad = 0
    for t in TWISTS[name]:
        T = np.array([t] + [0]*(d-1)); (U, p), (V, q) = site_modes(twisted(ker, L, T)), site_modes(twisted(ker, L, -T)); M = U.shape[1]; eps = M/len(U)
        flat = max(abs(p-eps).max(), abs(q-eps).max()); w = np.full(len(U), eps**2/2); E = [levels(U, V, w, n)[:2] for n in fillings(name, M)]
        if flat > 1e-10:                   # P(x,x) not exactly eps: H itself, and its distance from K on the sector (n, n)
            E = []
            for n in fillings(name, M):
                A, B = occupation(U, n), occupation(V, M-n); a, b = A.shape[1], B.shape[1]; I = np.eye(a*b); H = eps*n*I; K = 0*I
                for x in range(len(U)): X, Y = np.kron(A[x], np.eye(b)), np.kron(np.eye(a), B[x]); H = H - p[x]*q[x]*X@(I-Y); Z = X+Y-I; K = K + eps**2/2*Z@Z
                E.append(np.linalg.eigvalsh(H)[:2]); bad += np.linalg.norm(H-K, 2) > flat*len(U)
        print(f'E {name} L={L} t={t:.4f} ' + ' '.join(show(x[0]) + ',' + show(x[1]) for x in E))
        if name in CONST:
            e0, s0, C2, l = CONST[name]
            for n, x in zip(fillings(name, M), E): bad += x[0] < np.sin(t)**2*n*(M-n)/(2*C2*l*l*(d*L+4)**2*s0*s0*L**d) - 1e-10
    if name == 'broken': print('REFUSED: disconnected projection, energy at t=pi/2 is', show(E[0][0]) + ', the lower bound does not hold'); sys.exit(1)
    print(f'RESULT holes twist {name} L={L}: violations of the bounds: {bad}'); leave(bad)
def frames(it, label):
    dev, low, g0, cnt = 0, 9, 0, 0
    for F in it:
        w = np.linalg.norm(F, axis=1)**2; U = F.conj()/np.sqrt(w)[:, None]; M = F.shape[1]; e1 = levels(U, U, w, 1)
        for n in range(2, M//2+1): e = levels(U, U, w, n); r = e[1]/e1[1]; dev = max(dev, abs(r-1)); low = min(low, r); g0 = max(g0, abs(e[0]))
        cnt += 1
    ok = dev < 1e-7 and g0 < 1e-9; print(f'RESULT holes {label}: {cnt} frames, gap of n pairs = gap of one pair in all sectors: {ok}'); leave(not ok)
def graph(count, seed):
    rng = np.random.default_rng(seed); dev = 0; sec = 0
    for _ in range(count):
        M, E, eta = random_graph(rng); U, w = [], []
        for i in range(M):
            if eta[i] > 0: U.append(np.eye(M)[i]+0j); w.append(eta[i])
        for i, j, c, ph in E:
            for sg in (1, -1): u = np.zeros(M, complex); u[i] = 2**-.5; u[j] = sg*np.exp(1j*ph)/2**.5; U.append(u); w.append(c)
        if not U: continue
        deg = np.zeros(M); C = np.zeros((M, M)); Z = np.zeros((M, M), complex)
        for i, j, c, ph in E: deg[i] += c; deg[j] += c; C[i, j] += c; C[j, i] += c; Z[i, j] += c*np.exp(2j*ph); Z[j, i] += c*np.exp(2j*ph)
        lam = [eta[i]+eta[j]+deg[i]+deg[j]-C[i, j]-abs(Z[i, j]) for i in range(M) for j in range(i)]; f = min(np.linalg.eigvalsh(np.diag(deg)-C)[1], *lam)
        for n in range(1, M//2+1): dev = max(dev, abs(levels(np.array(U), np.array(U), w, n)[1]-f)/max(w)); sec += 1
    ok = dev < 1e-9; print(f'RESULT holes graph: {sec} sectors of {count} random weighted graphs, gap = closed formula: {ok}'); leave(not ok)
def rank_two():                            # control: four projections of rank two on C^4, K = sum (N-2)^2
    X, Y, Z, I = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1]), np.eye(2); G = [np.kron(X, I), np.kron(Y, I), np.kron(Z, X), np.kron(Z, Y), np.kron(Z, Z)]
    Ps = [(np.eye(4) + r)/2 for r in (1j*G[0]@G[1], 1j*G[1]@G[2], 1j*G[3]@G[4], G[4])]; out = []
    for n in (1, 2):
        A, H = transfer(4, n), transfer(4, 4-n); a, b = A.shape[2], H.shape[2]; K = 0
        for P in Ps: N = np.kron(np.einsum('ij,ijab', P, A), np.eye(b)) + np.kron(np.eye(a), np.einsum('ij,ijab', P, H)) - 2*np.eye(a*b); K = K + N@N
        out.append(np.linalg.eigvalsh(K)[1])
    print(f'levels above the ground state: one pair {show(out[0])}, two pairs {show(out[1])}'); print('REFUSED: for projections of rank two the gap of two pairs is smaller' if out[1] < out[0]-1e-6 else 'accepted'); sys.exit(1)
if __name__ == '__main__':
    m, a = sys.argv[1], sys.argv[2:]
    if m == 'twist': twist(a[0], int(a[1]))
    elif m == 'random': frames(random_frames(*map(int, a)), 'random M=%s N=%s' % tuple(a[:2]))
    elif m == 'near': frames(near_frames(a[0], *map(int, a[1:])), 'near ' + a[0])
    elif m == 'graph': graph(*map(int, a))
    else: rank_two()
