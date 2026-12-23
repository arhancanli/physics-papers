#!/usr/bin/env python3
"""Test, floating point, not part of the proof: two plaquettes, each with its localised electron, joined by one bond.
The Hamiltonian is built from (1.1) and (1.2) in the original variables (up to 19600 states) and diagonalised; the nine lowest
levels are compared with formula (3.4), and two local bounds of Lemma 5.3 with the exact ground state.
usage:  test_two_plaquettes.py [--equal-sites]     --equal-sites: hopping only between equal sites instead of the orbitals A and E
exit status 0: agreement; 2: refused."""
import itertools, sys, time
import numpy as np
from math import sqrt
from scipy import sparse as sp
from scipy.sparse.linalg import eigsh
U, tp = 5., 6.; t0 = time.time(); EQUAL = '--equal-sites' in sys.argv
J, DELTA, C0, EE, GG = .9729587, 1.0528529, 1.0283870, .0325949, .0011657                    # Table 2, printed by both certificates (J Delta/J, c0, e, g)
def states(M, k): return [sum(1 << i for i in c) for c in itertools.combinations(range(M), k)]
def onebody(T, k):
    M = len(T); B = states(M, k); ix = {c: i for i, c in enumerate(B)}; R = np.zeros((len(B), len(B)))
    for j, c in enumerate(B):
        for y in range(M):
            if not c >> y & 1: continue
            d = c ^ (1 << y); s1 = bin(c & ((1 << y)-1)).count('1')
            for x in range(M):
                if T[x, y] != 0 and not d >> x & 1: R[ix[d | 1 << x], j] += T[x, y]*(-1)**(s1+bin(d & ((1 << x)-1)).count('1'))
    return R
occ = lambda M, k: np.array([[c >> i & 1 for i in range(M)] for c in states(M, k)], float).reshape(-1, M)
ring = np.zeros((4, 4))
for i in range(4): ring[i, (i+1) % 4] = ring[(i+1) % 4, i] = -1.
def ham(np_, nu, nd, lam, V):
    M = 4*np_; T = np.zeros((M, M))
    for q in range(np_): T[4*q:4*q+4, 4*q:4*q+4] = ring
    if np_ == 2:
        for i in range(4):
            for j in range(4):
                if EQUAL: x = -lam*(i == j)
                else: x = -lam/2*(1 if i == j else -1) if (i-j) % 2 == 0 else 0.
                T[i, 4+j] = T[4+j, i] = x
    A, B = onebody(T, nu), onebody(T, nd); a, b = len(A), len(B); OA, OB = occ(M, nu), occ(M, nd); g = 2**np_
    H = sp.kron(sp.kron(sp.csr_matrix(A), sp.eye(b))+sp.kron(sp.eye(a), sp.csr_matrix(B)), sp.eye(g)); m = (OA[:, None, :]+OB[None, :, :]).reshape(-1, M); D = np.repeat(U*(OA[:, None, :]*OB[None, :, :]).sum(2).ravel()-(U+V)/2*m.sum(1), g).reshape(-1, g)
    G = sp.csr_matrix((g, g)); X = sp.csr_matrix([[0, 1.], [1, 0]])
    for q in range(np_):
        onp = np.array([(k >> (np_-1-q)) & 1 == 0 for k in range(g)], float); D = D+V*(m[:, 4*q:4*q+4].sum(1)[:, None]-4)*onp[None, :]; G = G+sp.kron(sp.kron(sp.eye(2**q), X), sp.eye(2**(np_-1-q)))
    return (H+sp.diags(D.ravel())-tp*sp.kron(sp.eye(a*b), G)).tocsr(), m
one = lambda nu, nd, V: np.linalg.eigvalsh(ham(1, nu, nd, 0, V)[0].toarray())
EP = {k: np.linalg.eigvalsh((sp.kron(onebody(ring, k), sp.eye(len(states(4, k))))+sp.kron(sp.eye(len(states(4, k))), onebody(ring, k))+sp.diags(U*(occ(4, k)[:, None, :]*occ(4, k)[None, :, :]).sum(2).ravel()-U*k)).toarray())[0] for k in (1, 2)}
Vc = sqrt((tp+EP[1]-EP[2])**2-tp**2); print('V_c=%.10f  levels N=2,4,6: %s' % (Vc, ' '.join('%.9f' % one(k, k, Vc)[0] for k in (1, 2, 3))))
S1 = np.array([[0, 1, 0], [1, 0, 1], [0, 1, 0]])/sqrt(2); iS2 = np.array([[0, -1, 0], [1, 0, -1], [0, 1, 0]])/sqrt(2); S3 = np.diag([-1., 0, 1]); I = np.eye(3); q = S3@S3
heff = lambda d: -(J*(np.kron(S1, S1)+np.kron(iS2, iS2)+DELTA*np.kron(S3, S3))+C0*np.eye(9)+EE*(np.kron(q, I)+np.kron(I, q))+GG*np.kron(q, q))+d*(np.kron(q, I)+np.kron(I, q))
def pair(kind, a, b):                             # coefficient of c_{b,dn}c_{a,up} in three pair operators of one plaquette
    if kind == 'd': return ((-1)**min(a, b) if {a, b} != {0, 3} else -1.) if (a-b) % 2 else 0.
    if kind == 'extended s': return 1. if (a-b) % 2 else 0.
    return 1. if a == b else 0.
worst = 0
for lam in (.05, .02, .005):
    v = 1.5; V = Vc-v*lam**2; d = (sqrt(tp**2+Vc**2)-sqrt(tp**2+V**2))/lam**2; E0 = 2*one(2, 2, V)[0]; low = []
    for k in (2, 3, 4, 5, 6):
        H, m = ham(2, k, k, lam, V); w, vec = eigsh(H, k=3, which='SA', tol=1e-13, ncv=40); low += list((np.sort(w)[:{2: 1, 3: 2, 4: 3, 5: 2, 6: 1}[k]]-E0)/lam**2)
        if k == 4: Om = vec[:, np.argmin(w)]; N1, N2 = np.repeat(m[:, :4].sum(1), 4), np.repeat(m[:, 4:].sum(1), 4)
    diff = abs(np.sort(low)-np.linalg.eigvalsh(heff(d))).max(); worst = diff; qx = sqrt((Om[N1 % 2 == 1]**2).sum()); q2 = sqrt((Om[(N1 % 2 == 1) & (N2 % 2 == 1)]**2).sum()); cor = {}
    for kind in ('d', 'extended s', 'on-site s'):
        x = 0.
        for a, b, c_, e in itertools.product(range(4), repeat=4):
            w_ = pair(kind, a, b)*pair(kind, c_, e)
            if w_: Ta = np.zeros((8, 8)); Ta[a, 4+c_] = 1; Tb = np.zeros((8, 8)); Tb[b, 4+e] = 1; x += 2*w_*(Om@(sp.kron(sp.kron(sp.csr_matrix(onebody(Ta, 4)), sp.csr_matrix(onebody(Tb, 4))), sp.eye(4))@Om))
        cor[kind] = x
    print('lambda=%.3f v=1.5: largest deviation of the nine levels from second order %.4f lambda^2;  |M Omega|=%.5f <= %.5f;  |M M Omega|=%.5f <= %.5f;  <Phi Phi\'>: d %.3f, extended s %.1e, on-site s %.1e' % (lam, diff, qx, 4*lam/.7025, q2, (2.2048+.05)*lam/(2*.7025), cor['d'], cor['extended s'], cor['on-site s']))
    if not (qx <= 4*lam/.7025 and q2 <= 2.2548*lam/1.405): print('REFUSED: a local bound is violated'); sys.exit(2)
if worst > 1e-3: print('REFUSED: the levels do not follow the second-order formula (deviation %.3f lambda^2 at lambda=0.005)' % worst); sys.exit(2)
print('RESULT test: levels agree to %.1e lambda^2 at lambda=0.005  (%.0f s)' % (worst, time.time()-t0))
