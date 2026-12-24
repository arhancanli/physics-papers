"""Exact ground states of the Bose-Hubbard model on the 3x3x3 torus with N = 2, 3 particles (no cut of the occupation numbers), program 1.
 - N = 2, (11.3): the energies of the two modes add up to M_p = 2 U rho - mu - 6 C_p, for all 27 wave vectors;
 - N = 2, the finite-volume form of (11.4):  V^-1 sum_p w_p gamma_p^2 (gamma_p+1)/M_p <= (3/4) G;
 - the energies of three twists lie between the two sides of Theorem 2.1; the ratio to the upper side is printed.
A box of this size tests single formulas, not the theorem, which is about large boxes.  Floating point; no part of the proof.
Usage: box_1.py [control]"""
import itertools
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sl
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
L, V = 3, 27
X = list(itertools.product(range(L), repeat=3))
ix = {x: i for i, x in enumerate(X)}
bonds = [(ix[x], ix[tuple((x[k] + (k == j)) % L for k in range(3))], j) for x in X for j in range(3)]


def space(N):
    S = np.array(list(itertools.combinations_with_replacement(range(V), N)), int).reshape(-1, N)
    O = np.zeros((len(S), V), np.int8)
    for k in range(N):
        np.add.at(O, (np.arange(len(S)), S[:, k]), 1)
    return O, {o.tobytes(): i for i, o in enumerate(O)}


def ham(N, U, phi, spc):
    O, d = spc
    R, C, W = [], [], []
    for x, y, j in bonds:
        q = np.nonzero(O[:, y])[0]
        P = O[q].copy()
        amp = np.sqrt(P[:, y] * (P[:, x] + 1.))
        P[:, y] -= 1
        P[:, x] += 1
        q = q.astype(np.int32)
        r = np.array([d[o.tobytes()] for o in P], np.int32)
        ph = np.exp(1j * phi[j] / L) if any(phi) else 1.
        R += [r, q]
        C += [q, r]
        W += [-amp * ph, -amp * np.conj(ph)]
    R, C, W = np.concatenate(R), np.concatenate(C), np.concatenate(W)
    M = sp.csr_matrix((W, (R, C)), shape=(len(O),) * 2)
    del R, C, W
    M.setdiag(U / 2 * (O.astype(np.float32) * (O - 1)).sum(1).astype(float))
    return M


def low(M):
    if M.shape[0] < 400:
        w, v = np.linalg.eigh(M.toarray())
    else:
        w, v = sl.eigsh(M, k=1, which='SA', tol=1e-11, v0=np.ones(M.shape[0]))
    return w[0], v[:, 0]


def mode(spc, p, sg, N, psi):                                 # a_p^* psi (sg = 1) or a_p psi (sg = -1)
    O, (O2, d2) = spc[N][0], spc[N + sg]
    f = np.zeros(len(O2), complex)
    for i, x in enumerate(X):
        ph = np.exp(1j * sg * 2 * np.pi * np.dot(p, x) / L) / np.sqrt(V)
        q = np.nonzero(O[:, i])[0] if sg < 0 else np.arange(len(O))
        P = O[q].copy()
        amp = np.sqrt(P[:, i] + (1. if sg > 0 else 0.))
        P[:, i] += sg
        np.add.at(f, np.array([d2[o.tobytes()] for o in P]), ph * amp * psi[q])
    return f


spc = {N: space(N) for N in range(1, 4)}
good, bad = True, False
for U in ((5.,) if CONTROL else (1., 5., 21.5)):
    for N in ((2,) if CONTROL else (2, 3)):
        H = {M: ham(M, U, (0, 0, 0), spc[M]) for M in (N - 1, N, N + 1) if M < 4}
        E, psi = low(H[N])
        psi = np.abs(psi)
        rho, mu = N / V, E - low(H[N - 1])[0]
        G = -(psi @ (ham(N, 0., (0, 0, 0), spc[N]) @ psi)) / (6 * V)
        err = tot = 0
        for p in itertools.product(range(L), repeat=3) if N == 2 else ():
            u, v = mode(spc, p, 1, N, psi), mode(spc, p, -1, N, psi)
            g, c = np.vdot(v, v).real, np.vdot(u, u).real
            M = (np.vdot(u, H[N + 1] @ u) - (E + mu) * c + np.vdot(v, H[N - 1] @ v) - (E - mu) * g).real
            Cp = np.mean([np.cos(2 * np.pi * k / L) for k in p])
            w = sum(np.sin(2 * np.pi * k / L)**2 for k in p)
            err = max(err, abs(M - ((1 if CONTROL else 2) * U * rho - mu - 6 * Cp)), abs(c - g - 1))
            tot += w * g * g * (g + 1) / M if w > 1e-9 else 0
        if CONTROL:
            bad = err < .1
            print('refuted: mode energies with U rho in the place of 2 U rho, largest error %.3f' % err if not bad else 'WRONG')
            continue
        tw = [(low(ham(N, U, ph, spc[N]))[0] - E) / (rho * sum(q * q for q in ph) * L) for ph in ((np.pi, 0, 0), (np.pi / 2, np.pi / 2, 0), (np.pi,) * 3)]
        ok = err < 1e-9 and tot / V <= .75 * G and all(1e-4 / 8 * U / (U + 26) * rho <= a <= 1 for a in tw)
        good &= ok
        text = 'mode energies exact to 1e-9; %.1e <= (3/4)G = %.4f; ' % (tot / V, .75 * G) if N == 2 else ''
        print('U = %4.1f, N = %d: %stwist energy / upper side %s' % (U, N, text, ' '.join('%.3f' % a for a in tw)), 'ok' if ok else 'BAD', flush=True)
print(('RESULT CONTROLS REFUTED' if not bad else 'RESULT FAIL') if CONTROL else 'RESULT PASS' if good else 'RESULT FAIL')
