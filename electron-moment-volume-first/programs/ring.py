"""Toy ring (floating point, full spectra): filled Dirac sea on n sites, one massive boson per site, contact charge force. It tests the lemmas on the blocks and on the zero of 1 - K, not the constants.
(1) the alpha^2 coefficient of E_1 - E_0 stays bounded in n while E_0 alone is extensive; (2) the blocks K_m decay faster than e^{-m tau}; (3) the zero of 1 - K gives E_1 - E_0.
usage: python -B ring.py [6]     (with 6: also six sites in part 1, 270 MB)"""
import sys, itertools, math, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh, expm_multiply
from common import Tests, peak
T = Tests()
def ferm(n, N):
    st = [s for s in range(1 << (2*n)) if bin(s).count('1') == N]; ix = {s: i for i, s in enumerate(st)}
    def hop(a, b):   # c_a* c_b
        r, c, v = [], [], []
        for j, s in enumerate(st):
            if s >> b & 1:
                t = s ^ (1 << b); sg = bin(t & ((1 << b)-1)).count('1')
                if not t >> a & 1:
                    sg += bin(t & ((1 << a)-1)).count('1'); r.append(ix[t | 1 << a]); c.append(j); v.append((-1.)**sg)
        return sp.csr_matrix((v, (r, c)), shape=(len(st),)*2)
    return len(st), hop
def bos(n, M):
    st = [t for t in itertools.product(range(M+1), repeat=n) if sum(t) <= M]; ix = {t: i for i, t in enumerate(st)}
    X = []
    for x in range(n):
        r, c, v = [], [], []
        for j, t in enumerate(st):
            u = t[:x]+(t[x]+1,)+t[x+1:]
            if u in ix: r.append(ix[u]); c.append(j); v.append(math.sqrt(t[x]+1))
        A = sp.csr_matrix((v, (r, c)), shape=(len(st),)*2); X.append(A+A.T)
    return len(st), X, sp.diags([float(sum(t)) for t in st])
sx, sz = np.array([[0, 1], [1, 0.]]), np.diag([1., -1.])
def parts(n, q, om, M=3):
    d, hop = ferm(n, n+q); db, X, Nb = bos(n, M)
    k = 2*np.pi*np.arange(n)/n; h = np.zeros((2*n, 2*n), complex)
    for x in range(n):
        for y in range(n):
            f = np.exp(1j*k*(x-y))/n
            h[2*x:2*x+2, 2*y:2*y+2] = (f*(1+0.5*(1-np.cos(k)))).sum()*sz + (f*np.sin(k)).sum()*sx
    # sin k part is imaginary antisymmetric in x-y: rotate the second component by i to make D real
    U = np.kron(np.eye(n), np.diag([1, 1j])); h = U.conj().T@h@U; assert abs(h.imag).max() < 1e-12; h = h.real
    s1 = np.array([[0, 1j], [-1j, 0]])   # sigma_x after the rotation (hermitian)
    F0 = sum(h[a, b]*hop(a, b) for a in range(2*n) for b in range(2*n) if abs(h[a, b]) > 1e-13)
    I = sp.identity(d); H0 = sp.kron(F0, sp.identity(db))+om*sp.kron(I, Nb); V1 = 0; VC = 0
    for x in range(n):
        J = 1j*hop(2*x, 2*x+1); J = J+J.conj().T
        V1 = V1+sp.kron(J, X[x]); R = hop(2*x, 2*x)+hop(2*x+1, 2*x+1)-I; VC = VC+0.5*sp.kron(R@R, sp.identity(db))
    return H0.tocsr(), V1.tocsr(), VC.tocsr()
def low(H):
    w, v = eigsh(H, k=1, which='SA', tol=1e-13, ncv=24); return w[0], v[:, 0]
print('part 1: E_q = e0 + alpha e2 + alpha^2 e4; boson energy 0.6'); A = [0.01, 0.02, 0.03]; R = []
for n in (2, 3, 4, 5)+((6,) if '6' in sys.argv else ()):
    c = []
    for q in (0, 1):
        H0, V1, VC = parts(n, q, 0.6); e = [low(H0)[0]]+[low(H0+math.sqrt(a)*V1+a*VC)[0] for a in A]; c.append(np.polyfit([0]+A, e, 3)[::-1]); del H0, V1, VC
    R.append((n, c[0][2], c[1][2]-c[0][2])); print(f'n={n} vacuum e4={c[0][2]:+.5f}  difference of the charges: e2={c[1][1]-c[0][1]:+.6f} e4={c[1][2]-c[0][2]:+.5f}', flush=True); peak()
T.test('alpha^2 coefficient of the difference bounded, of the vacuum extensive', all(.13 < r[2] < .17 for r in R) and all(b[1]-a[1] < -.09 for a, b in zip(R[:-1], R[1:])))
tau, m, al = 2.0, 9, 0.15
def blocks(om, damage=False):
    print(f'part 2: K_m e^(m tau), tau={tau}, alpha={al}, boson energy {om}', '(free vacuum factor)' if damage else ''); out = []
    for n in (2, 3, 4, 5) if not damage else (2, 3):
        amp = []
        for q in (0, 1):
            H0, V1, VC = parts(n, q, om); e0, v = low(H0); H = H0+math.sqrt(al)*V1+al*VC; E = low(H)[0]; u = v.astype(complex); a = [1.]
            for j in range(m): u = expm_multiply(-tau*(H-e0*sp.identity(H.shape[0])), u); a.append((v.conj()@u).real)
            amp.append((np.array(a), E, e0)); del H0, V1, VC, H
        G = amp[1][0]/(1 if damage else amp[0][0]); K = np.zeros(m+1)
        for j in range(1, m+1): K[j] = G[j]-sum(K[i]*G[j-i] for i in range(1, j))
        gap = amp[1][1]-amp[0][1]-(amp[1][2]-amp[0][2]); f = lambda x: 1-sum(K[j]*x**j for j in range(1, m+1)); lo, hi = 0.3, 3.0
        for _ in range(80): mid = (lo+hi)/2; lo, hi = (mid, hi) if f(mid) > 0 else (lo, mid)
        out.append((abs(K[9]/K[3]), abs(math.log(lo)/tau-gap))); print(f'n={n}', ' '.join(f'{x:+.1e}' for x in K[1:]), f'| zero {math.log(lo)/tau:+.7f} exact {gap:+.7f}', flush=True); peak()
    return out
g = blocks(.6); T.test('blocks fall for every n, zero of 1 - K = E_1 - E_0', all(x[0] < 1e-4 and x[1] < 1e-6 for x in g))
g = blocks(.05); T.control('almost massless boson: decay lost', all(x[0] > 1e-3 for x in g) and max(x[1] for x in g) > 1e-3)
g = blocks(.6, True); T.control('free vacuum factor in the denominator', all(x[1] > 1e-3 for x in g)); T.end()
