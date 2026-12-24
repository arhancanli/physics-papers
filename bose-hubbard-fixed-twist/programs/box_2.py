"""The 3x3x3 torus, program 2, written separately from box_1.py (configurations as sorted lists of positions).
 - Lemma 5.3: upper bound for the energy of a twist, and the excess energy at zero field (5.4);
 - Lemma 5.2: E(j phi)-E(0) <= j^2 (E(phi)-E(0)) for j = 2, 3;     - Lemma 5.4: energy at density N/27.
Floating point; no part of the proof.  Usage: box_2.py [control]"""
import itertools
import sys
from collections import Counter
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
L = 3
sites = list(itertools.product(range(L), repeat=3))
ix = {s: i for i, s in enumerate(sites)}


def matrix(N, U, ph):
    B = list(itertools.combinations_with_replacement(range(27), N))
    I = {b: k for k, b in enumerate(B)}
    r, c, v = [], [], []
    for k, b in enumerate(B):
        n = Counter(b)
        r.append(k)
        c.append(k)
        v.append(U / 2 * sum(m * (m - 1) for m in n.values()))
        for y, m in n.items():
            for j in range(3):
                for s in (1, -1):
                    z = list(sites[y])
                    z[j] = (z[j] + s) % L
                    x = ix[tuple(z)]
                    l = list(b)
                    l.remove(y)
                    mx = l.count(x)
                    l.append(x)
                    r.append(I[tuple(sorted(l))])
                    c.append(k)
                    v.append(-np.sqrt(m * (mx + 1)) * np.exp(-1j * s * ph[j] / L))
    return sp.csr_matrix((v, (r, c)), shape=(len(B),) * 2)


def ground(M):
    w, V = sl.eigsh(M, k=1, which='SA', tol=1e-10, v0=np.ones(M.shape[0], complex))
    return w[0], V[:, 0]


good = True
for U in ((1.,) if CONTROL else (1., 21.5)):
    for N in ((2,) if CONTROL else (2, 3)):
        H0 = matrix(N, U, (0, 0, 0))
        e0 = ground(H0)[0]
        rho = N / 27
        for ph in ((np.pi / 3, 0, 0), (np.pi / 2, np.pi / 4, 0), (1., .5, -.7))[:1 if CONTROL else 3]:
            e1, psi = ground(matrix(N, U, ph))
            f2 = np.dot(ph, ph)
            up = (e1 - e0) / (rho * f2 * L)
            ex = (np.vdot(psi, H0 @ psi).real - e0) / (4 * f2 * rho * L)
            mult = [(ground(matrix(N, U, tuple(j * x for x in ph)))[0] - e0) / (e1 - e0) for j in (2, 3)]
            if CONTROL:
                good = up > .9 and mult[0] > 3
                print('refuted: upper bound with 0.9 rho, the ratio is %.4f' % up if up > .9 else 'WRONG')
                print('refuted: factor 3 in the place of 4 for a doubled twist, the ratio is %.3f' % mult[0] if mult[0] > 3 else 'WRONG')
                continue
            ok = up <= 1 and -1e-9 <= ex <= 1 and mult[0] <= 4 and mult[1] <= 9
            good &= ok
            print('U = %4.1f, N = %d: energy/upper bound %.4f; excess/bound %.4f; multiples %.3f <= 4, %.3f <= 9' % (U, N, up, abs(ex), *mult), 'ok' if ok else 'BAD', flush=True)
        if not CONTROL:
            b = -6 * 27 * (rho * (1 - rho) + 17 / 64 * rho**2)
            good &= e0 <= b
            print('U = %4.1f, N = %d: E = %.4f <= %.4f' % (U, N, e0, b), 'ok' if e0 <= b else 'BAD')
print(('RESULT CONTROLS REFUTED' if good else 'RESULT FAIL') if CONTROL else 'RESULT PASS' if good else 'RESULT FAIL')
