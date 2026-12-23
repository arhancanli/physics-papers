# A topological band: the lower band of the checkerboard lattice with flux, two sites per cell, Chern number of modulus 1.  The projection decays
# exponentially but has no finite range; P(x,x) = 1/2 on the L x L torus at zero twist.  The band is taken from the real-space hopping matrix with twisted
# boundary conditions; the energies come from the operators of program 1 (particles a, h) and of program 2 (electrons).
# Tested: both agree; the gap of n pairs is the gap of one pair (Conjecture 1.9, M = 9 and 16); for L = 3 E_n(pi,0) is BELOW E_n(0).   usage: chern.py L NMAX
import sys, itertools, numpy as np
from scipy.sparse.linalg import LinearOperator, eigsh
from holes import site_modes, occupation, show
from electrons import density
pi = np.pi; L, nmax = map(int, sys.argv[1:]); g, t2 = np.exp(1j*pi/4), .7; hop = {}
for R, h in (((0, 0), g), ((-1, 1), g), ((-1, 0), 1/g), ((0, 1), 1/g)): hop[R, 0, 1] = h; hop[(-R[0], -R[1]), 1, 0] = np.conj(h)      # neighbours
for R, h in (((1, 0), t2), ((-1, 0), t2), ((0, 1), -t2), ((0, -1), -t2)): hop[R, 0, 0] = h; hop[R, 1, 1] = -h                         # second neighbours
cells = list(itertools.product(range(L), repeat=2)); M = len(cells)
def band(t):                                # columns: orthonormal basis of the lower band on the torus with twist t
    H = np.zeros((2*M, 2*M), complex)
    for (R, a, b), h in hop.items():
        for q, c in enumerate(cells): y = [c[i]+R[i] for i in (0, 1)]; m = [z//L for z in y]; H[2*cells.index(tuple(z % L for z in y))+a, 2*q+b] += h*np.exp(-1j*np.dot(t, m))
    e, V = np.linalg.eigh(H); assert np.abs(H-H.conj().T).max() < 1e-12 and e[M]-e[M-1] > .5; return V[:, :M]
def low(f, a, b):
    if a*b < 400: return np.linalg.eigvalsh(np.array([f(x) for x in np.eye(a*b, dtype=complex)]).T)[:2]
    return np.sort(eigsh(LinearOperator((a*b,)*2, matvec=f, dtype=complex), k=3, which='SA', tol=1e-11, ncv=40, v0=np.random.default_rng(0).normal(size=a*b)+0j)[0])[:2]
def energies(t, n):
    F, G = band(np.array(t)), band(-np.array(t)); (U, p), (V, q) = site_modes(F@F.conj().T), site_modes(G@G.conj().T); A, B = occupation(U, n), occupation(V, M-n).transpose(0, 2, 1); a, b = A.shape[1], B.shape[1]
    def one(v): x = A@v.reshape(1, a, b); return -np.tensordot(p*q, x - x@B, 1).ravel()
    X, Y = density(F, n), density(G.conj(), n).transpose(0, 2, 1); c, d = X.shape[1], Y.shape[1]
    return low(one, a, b), low(lambda v: -np.sum(X@(v.reshape(1, c, d)@Y), axis=0).ravel(), c, d)
k = 2*pi*np.arange(24)/24; h = lambda p, q: np.linalg.eigh(sum(np.exp(-1j*(R[0]*p+R[1]*q))*v*np.outer(np.eye(2)[a], np.eye(2)[b]) for (R, a, b), v in hop.items()))[1][:, 0]
u = np.array([[h(p, q) for q in k] for p in k]); link = lambda x, y: np.einsum('ija,ija->ij', x.conj(), y); X, Y = np.roll(u, -1, 0), np.roll(u, -1, 1); XY = np.roll(X, -1, 1)
chern = np.angle(link(u, X)*link(X, XY)*link(XY, Y)*link(Y, u)).sum()/2/pi; bad = abs(abs(chern)-1) > 1e-9; F = band(np.zeros(2)); bad += abs((abs(F)**2).sum(1)-.5).max() > 1e-12; gaps, shift = [], []
for n in range(1, nmax+1):
    (a, b), (c, d) = energies((0., 0.), n), energies((pi, 0.), n); bad += abs(a[0]-b[0]) > 1e-9 or abs(c[0]-d[0]) > 1e-9 or abs((a[1]-a[0])-(b[1]-b[0])) > 1e-9 or abs(a[0]+n/2) > 1e-9; gaps.append(a[1]-a[0]); shift.append(c[0]-a[0])
bad += max(abs(np.array(gaps)-gaps[0])) > 1e-9; print(f'gaps for n = 1 to {nmax}: ' + ' '.join(map(show, gaps))); print(f'E_n(pi,0) - E_n(0): ' + ' '.join(map(show, shift)))
print(f'RESULT chern L={L}: Chern number of modulus {abs(chern):.0f}, both programs agree, gap of n pairs = gap of one pair: {bad == 0}'); sys.exit(int(bad > 0))
