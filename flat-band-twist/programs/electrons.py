# Program 2.  Electrons, no hole transformation: wave functions psi[up, down] on sorted tuples, bands from Bloch vectors at the shifted momenta
# (2 pi j + t)/L.  H = -sum_x n_up(x) n_down(x) with projected operators; for frames K psi = sum_x w_x [n_x,[n_x,psi]].  Shares only inputs.py with holes.py.
# usage: electrons.py twist MODEL L | graph COUNT SEED | random M N COUNT SEED | near MODEL COUNT SEED | rank_two | figure MODEL L n [FIRST LAST] | pairs MODEL L
import sys, itertools, numpy as np
from scipy.linalg import eigh
from scipy.sparse.linalg import LinearOperator, eigsh
from inputs import *
_A = {}
show = lambda x: f'{round(float(x), 6)+0:.6f}'
leave = lambda bad: sys.exit(int(bool(bad)))
def annihilate(M, n):                      # a_m : n-particle space -> (n-1)-particle space
    if (M, n) not in _A:
        B, b = list(itertools.combinations(range(M), n)), {t: i for i, t in enumerate(itertools.combinations(range(M), n-1))}; A = np.zeros((M, len(b), len(B)))
        for J, t in enumerate(B):
            for p, m in enumerate(t): A[m, b[t[:p]+t[p+1:]], J] = (-1)**p
        _A[M, n] = A
    return _A[M, n]
def density(F, n): c = np.tensordot(F, annihilate(F.shape[1], n), 1); return c.conj().transpose(0, 2, 1)@c     # c_x = sum_m F[x,m] a_m
def frame(name, L, t):                     # rows: sites, columns: band states with momenta (2 pi j + t)/L ; P^t = F F^+
    d, g = bloch(name); R = np.array(list(itertools.product(range(L), repeat=d))); out = []
    for j in itertools.product(range(L), repeat=d): k = (2*pi*np.array(j) + t)/L; out.append(np.kron(np.exp(1j*R@k), g(k))/L**(d/2))
    return np.array(out).T
def lowest(name, L, t, nu, nd, k=3, vec=False):    # H with nu up and nd down electrons; both species feel the same charge twist
    d = bloch(name)[0]; T = np.array([t] + [0]*(d-1)); U, D = density(frame(name, L, T), nu), density(frame(name, L, -T).conj(), nd); a, b = U.shape[1], D.shape[1]
    if a*b <= 1000: return eigh(-np.einsum('xac,xbd->abcd', U, D, optimize=True).reshape(a*b, a*b), eigvals_only=True)
    f = lambda v: -np.sum(U@(v.reshape(1, a, b)@D.transpose(0, 2, 1)), axis=0).ravel()
    return np.sort(eigsh(LinearOperator((a*b,)*2, matvec=f, dtype=complex), k=k, which='SA', tol=1e-11, ncv=40, v0=np.random.default_rng(1).normal(size=a*b)+0j)[0])
def twist(name, L):
    d, g = bloch(name); s = len(g(np.zeros(d))); M = L**d; eps = 1/s; bad = 0; E1 = None
    for t in TWISTS[name]:
        E = [lowest(name, L, t, n, n)[:2] + eps*n for n in fillings(name, M)]; T = np.array([t] + [0]*(d-1))
        F, G = frame(name, L, T), frame(name, L, -T); P, Q = F@F.conj().T, G@G.conj().T; pair = eps - eigh(P*Q.conj(), eigvals_only=True)[-1]; bad += abs(pair-E[0][0]) > 1e-9
        flat = abs(np.diag(P)-eps).max() < 1e-10
        print(f'E {name} L={L} t={t:.4f} ' + ' '.join(show(x[0]) + ',' + show(x[1]) for x in E))
        if t == 0: E0 = E
        if t == .1 and flat:                                        # E_n(t) = n(M-n)/(M-1) E_1(t) up to order t^4
            for n, x in zip(fillings(name, M), E): bad += abs(x[0]/(n*(M-n)/(M-1)*E[0][0]) - 1) > 1e-3
    if name == 'nonuniform':
        x = E[-1][0]-E0[-1][0]; print(f'E(pi)-E(0) = {x:.4f}, E(0)+eps n = {E0[-1][0]:.4f}'); print('REFUSED: without uniform pairing the energy at zero twist is not the minimum' if x < -1e-3 else 'accepted'); sys.exit(1)
    if name != 'sawtooth':                                          # pair breaking: lowest energy with (nu, nd) electrons is -eps min(nu, nd)
        for nu, nd in ((1, 0), (2, 1), (3, 1), (3, 2)):
            if M <= 9: bad += abs(lowest(name, L, 0, nu, nd)[0] + eps*min(nu, nd)) > 1e-8 if nd else 0
    print(f'RESULT electrons twist {name} L={L}: one-pair formula, curvature ratio and pair-breaking energy violated in {bad} cases'); leave(bad)
def ad2(F, n):                             # sum_x w_x ad(n_x)^2 on matrices over the n-particle space, F[x] = sqrt(w_x) conj(v_x)
    w = np.linalg.norm(F, axis=1)**2; A = density(F/np.sqrt(w)[:, None], n); D = A.shape[1]; S = np.tensordot(w, A@A, 1); I = np.eye(D)
    return np.kron(S, I) + np.kron(I, S.T) - 2*np.einsum('x,xac,xdb->abcd', w, A, A, optimize=True).reshape(D*D, D*D)
_V = {}
def top(M, k):                             # V_k: matrices with sum_m a_m psi a_m^+ = 0
    if (M, k) not in _V:
        A = annihilate(M, k); T = np.einsum('mpa,mqb->pqab', A, A).reshape(A.shape[1]**2, -1); e, B = np.linalg.eigh(T.T@T); _V[M, k] = B[:, e < 1e-9]
    return _V[M, k]
def level(F, k): B = top(F.shape[1], k); return eigh(B.T@ad2(F, k)@B, eigvals_only=True, subset_by_index=[0, 0])[0]
def frames(it, label):
    low, cnt = 99, 0
    for F in it: e = level(F, 1); low = min([low] + [level(F, k)/e for k in range(2, F.shape[1]//2+1)]); cnt += 1
    ok = low > 1 - 1e-9; print(f'RESULT electrons {label}: {cnt} frames, smallest ratio lowest level on V_k / lowest level on V_1: {low:.6f}, never below 1: {ok}'); leave(not ok)
def graph(count, seed):
    rng = np.random.default_rng(seed); dev = 0; sec = 0
    for _ in range(count):
        M, E, eta = random_graph(rng); F = [np.sqrt(eta[i])*np.eye(M)[i] for i in range(M) if eta[i] > 0]; lam = np.zeros((M, M)); W = np.zeros((M, M)); ph2 = {}
        for i, j, c, ph in E:
            F += [np.sqrt(c/2)*(np.eye(M)[i] + s*np.exp(-1j*ph)*np.eye(M)[j]) for s in (1, -1)]; W[i, j] += c; W[j, i] += c; ph2[i, j] = ph2.get((i, j), 0) + c*np.exp(2j*ph)
        if not F: continue
        cand = [np.sort(np.linalg.eigvalsh(np.diag(W.sum(0))-W))[1]]
        for i in range(M):
            for j in range(i+1, M): cand.append(eta[i]+eta[j]+W[i].sum()+W[j].sum()-W[i, j]-abs(ph2.get((i, j), 0)))
        g = 1e99; F = np.array(F)
        for n in range(1, M//2+1): g = min(g, level(F, n)); dev = max(dev, abs(g-min(cand))/(abs(F)**2).sum(1).max()); sec += 1
    ok = dev < 1e-9; print(f'RESULT electrons graph: {sec} sectors of {count} random weighted graphs, gap = closed formula: {ok}'); leave(not ok)
def rank_two():
    s = [np.array([[0, 1], [1, 0]]), None, np.diag([1, -1])]; I = np.eye(2); out = []
    Ps = [(np.eye(4)+np.kron(x, y))/2 for x, y in ((s[2], I), (s[0], I), (I, s[2]), (I, s[0]))]            # generators of SU(2) x SU(2)
    for k in (1, 2):
        A = annihilate(4, k); D = A.shape[2]; K = 0
        for P in Ps: N = np.einsum('mpa,mn,npb->ab', A, P, A); ad = np.kron(N, np.eye(D)) - np.kron(np.eye(D), N.T); K = K + ad@ad
        B = top(4, k); out.append(np.linalg.eigvalsh(B.T@K@B)[0])
    print(f'lowest level on V_1 {show(out[0])}, on V_2 {show(out[1])}'); print('REFUSED: for projections of rank two the lowest level on V_2 is smaller' if out[1] < out[0]-1e-6 else 'accepted'); sys.exit(1)
def pairs(name, L):                        # control: the inequality E_n(t) >= n(M-n)/(M-1) E_1(t), true to second order in t, is false
    d, g = bloch(name); eps = 1/len(g(np.zeros(d))); M = L**d; n = min(3, M//2); r = (lowest(name, L, pi/2, n, n)[0]+eps*n)/(n*(M-n)/(M-1)*(lowest(name, L, pi/2, 1, 1)[0]+eps))
    print(f'{name} L={L} n={n} t=pi/2: ratio {r:.4f}'); print('REFUSED: the sharp constant of the curvature fails at finite twist' if r < 1-1e-6 else 'accepted'); sys.exit(1)
def figure(name, L, n, first=0, last=32): # one curve of Figure 1(b), or a part of it
    e0 = lowest(name, L, 0, n, n)[0]; r = n/L; y = [L*(lowest(name, L, 2*pi*j/32, n, n)[0]-e0)/(r*(1-r)) for j in range(first, last+1)]
    print(f'curve {name} L={L} n={n}: ' + ' '.join(f'({(first+j)/32:.5f},{v+1e-9:.4f})' for j, v in enumerate(y))); print('RESULT electrons figure: energy difference times L/(rho(1-rho)) against t/(2 pi)')
if __name__ == '__main__':
    m, a = sys.argv[1], sys.argv[2:]
    if m == 'twist': twist(a[0], int(a[1]))
    elif m == 'random': frames(random_frames(*map(int, a)), 'random M=%s N=%s' % tuple(a[:2]))
    elif m == 'near': frames(near_frames(a[0], *map(int, a[1:])), 'near ' + a[0])
    elif m == 'graph': graph(*map(int, a))
    elif m == 'pairs': pairs(a[0], int(a[1]))
    elif m == 'figure': figure(a[0], *map(int, a[1:]))
    else: rank_two()
