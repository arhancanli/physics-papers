"""Program A for Proposition 3.2 (one block): (H1), (H2), (H3) with error bounds.

Method.  Matrices of the plaquette in the 25 sectors (number of up electrons, number of down electrons) are written down exactly.
A floating-point eigenbasis is only a guess; residuals and all later sums are evaluated in ball arithmetic (python-flint), and Lemma A.1
of the paper turns the residuals into error bounds.  The localised electron is solved by hand (two by two matrices).
usage: block_a.py [U] [V]      defaults 2 2 (the model of the paper); U and V must be multiples of 1/4
exit status 0: hypotheses proved;  2: refused
"""
import sys
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec = 200
U = float(sys.argv[1]) if len(sys.argv) > 1 else 2.0
V = float(sys.argv[2]) if len(sys.argv) > 2 else 2.0
assert U * 4 == round(U * 4) and V * 4 == round(V * 4)
up = lambda x: float(arb(x).upper()) * (1 + 1e-13) + 1e-300


def refuse(why):
    print('REFUSED U=%g V=%g: %s' % (U, V, why)); sys.exit(2)


def mat(a):
    return arb_mat([[arb(float(x)) for x in r] for r in np.atleast_2d(a)])


def fro(a):
    return up(sum((a[i, j] * a[i, j] for i in range(a.nrows()) for j in range(a.ncols())), arb(0)).sqrt())


# Fock space of the four plaquette sites, mode = 2*site + spin, tensor-product form of the fermion operators
sz, cr1, one = np.diag([1., -1.]), np.array([[0, 0], [1., 0]]), np.eye(2)


def creator(k):
    r = np.eye(1)
    for j in range(8):
        r = np.kron(r, sz if j < k else (cr1 if j == k else one))
    return r


C = [creator(k) for k in range(8)]
cd = lambda i, s: C[2 * (i % 4) + s]
num = [np.diag(c @ c.T) for c in C]
h = np.diag(sum(U * (num[2 * i] - .5) * (num[2 * i + 1] - .5) for i in range(4)))
for i in range(4):
    for s in (0, 1):
        x = cd(i, s) @ cd(i + 1, s).T
        h = h - x - x.T
nup = sum(num[2 * i] for i in range(4)).round().astype(int)
ndn = sum(num[2 * i + 1] for i in range(4)).round().astype(int)
S, eta, D = {}, 0., 0.
for a in range(5):
    for b in range(5):
        ix = np.where((nup == a) & (ndn == b))[0]
        m = h[np.ix_(ix, ix)]
        assert np.all(m * 16 == np.round(m * 16))                     # the matrix is represented exactly
        lam, Q = np.linalg.eigh(m)
        M, q = mat(m), mat(Q)
        L = arb_mat([[arb(float(lam[i])) if i == j else arb(0) for j in range(len(ix))] for i in range(len(ix))])
        R = fro(M * q - q * L)
        d = fro(q.transpose() * q - mat(np.eye(len(ix))))
        assert d < 1e-6
        eta, D = max(eta, R + 2.1 * fro(M) * d), max(D, d)            # |h - Q' L Q'^T| <= eta, Q' orthogonal, |Q - Q'| <= D
        S[a, b] = (lam, q, ix)
print('sectors %d, eta = %.1e, orthogonality %.1e' % (len(S), eta, D))
w = lambda N: ((arb(V) / 2 * (N - 3)) ** 2 + arb(9) / 16).sqrt()       # levels of the localised electron: -w(N), +w(N)
E2, E4 = arb(float(S[1, 1][0][0])), arb(float(S[2, 2][0][0]))
mu = (E4 - E2) / 2 - (w(4) - w(2)) / 2
e0 = E2 - w(2) - 2 * mu
err = 10 * eta                                                        # |k - k'| <= err, error of every level <= err
levels = []
for (a, b), (lam, q, ix) in S.items():
    for n, x in enumerate(lam):
        for sg in (-1, 1):
            if (a, b) in ((1, 1), (2, 2)) and n == 0 and sg == -1:
                continue
            levels.append((float(arb(float(x)) + sg * w(a + b) - mu * (a + b) - e0), a + b))
levels.sort()
Gam = levels[0][0] - err - 1e-12
if Gam <= 0:
    refuse('(H1) fails, another level is lowest (N=%d)' % levels[0][1])
print('mu* = %s' % (mu + arb(0, eta)).str(14))
print('(H1) kernel: one vector with N=2, one with N=4; all other levels >= %.6f; next: %s' % (Gam, [(round(x, 6), n) for x, n in levels[:7:3]]))
# kernel vectors of the plaquette, error by the sin-theta theorem
dv = D + max(2 * eta / (float(S[q][0][1] - S[q][0][0]) - 2 * eta) for q in ((1, 1), (2, 2)))


def glue(N):                                                          # orthonormal eigenvectors (lower, upper) as columns
    a = arb(V) / 2 * (N - 3)
    x, y = arb(3) / 4, a + w(N)
    r = (x * x + y * y).sqrt()
    return (x / r, y / r), (y / r, -x / r)


def full(q):
    v = arb_mat(256, 1)
    for i, k in enumerate(S[q][2]):
        v[int(k), 0] = S[q][1][i, 0]
    return v


f = {-1: (full((1, 1)), glue(2)[0]), 1: (full((2, 2)), glue(4)[0])}
r2 = arb(2).sqrt()
letters = {}
for name, (x, y) in (('A', (0, 2)), ('E', (1, 3))):
    for s in (0, 1):
        z = mat(cd(x, s) - cd(y, s))
        letters[name, s, 1] = z
        letters[name, s, 0] = z.transpose()


def components(vec, op):                                              # coordinates of (letter * vector) in the joint eigenbasis
    v, g = vec
    u, out = op * v, {}
    for q, (lam, Q, ix) in S.items():
        part = arb_mat([[u[int(k), 0] / r2] for k in ix])
        if all(bool(part[i, 0].contains(0)) and part[i, 0].rad() < 1e-30 for i in range(len(ix))):
            continue
        c = Q.transpose() * part
        N = sum(q)
        G = glue(N)
        lst = []
        for i in range(len(ix)):
            for r, sg in ((0, -1), (1, 1)):
                lst.append((c[i, 0] * (G[r][0] * g[0] + G[r][1] * g[1]), arb(float(lam[i])) + sg * w(N) - mu * N - e0))
        out[q] = lst
    return out


comp = {(k, l): components(f[k], letters[l]) for k in f for l in letters}


def amplitude(kl, i, j, kr):                                          # <f_kl| i exp(-s k) j |f_kr> as a list (weight, energy)
    a, b, out = comp[kl, (i[0], i[1], 1 - i[2])], comp[kr, j], []
    for q in a:
        if q in b:
            for (x, e), (y, _) in zip(a[q], b[q]):
                p = x * y
                if not (p.contains(0) and abs(float(p.mid())) < 1e-40 and float(p.rad()) < 1e-40):
                    out.append((p, e))
    return out


def integral(x, y):
    return sum((p * r / (e + g) for p, e in x for r, g in y), arb(0))


J0 = Z = F = arb(0)
words = 0
for i in letters:
    for j in letters:
        words += 1
        if i[2] == j[2]:
            a = amplitude(1, i, j, -1) if i[2] else amplitude(-1, i, j, 1)
            J0 += integral(a, a)
        else:
            p, m = amplitude(1, i, j, 1), amplitude(-1, i, j, -1)
            pp, mm, pm = integral(p, p), integral(m, m), integral(p, m)
            Z += (pp + mm - 2 * pm) / 4
            F += (pp - mm) / 4
g = Gam - err
one_int = (2 * (dv + D) / g + err / (2 * g * g)) * 1.1                # Lemma A.1, factor 1.1 for norms slightly above one
tot = 32 * one_int + 1e-20
ball = lambda x, e: x + arb(0, e)
J0, Z, F = ball(J0, tot), ball(Z, tot), ball(F, tot)
Delta = 4 * Z / J0
print('words %d, error of J0, Delta J0/4, F at most %.1e' % (words, tot))
print('(H2) J0 = %s   Delta = %s   F = %s' % (J0.str(9), Delta.str(8), F.str(8)))


def pair(sign):
    P = np.zeros((256, 256))
    for i in range(4):
        P += sign ** i * (cd(i + 1, 1).T @ cd(i, 0).T + cd(i, 1).T @ cd(i + 1, 0).T)
    ov = f[-1][1][0] * f[1][1][0] + f[-1][1][1] * f[1][1][1]
    return ball(2 * ov * (f[-1][0].transpose() * mat(P) * f[1][0])[0, 0], 40 * dv)


cD, cS = pair(-1), pair(1)
print('(H3) c_D = %s (absolute value)   nearest-neighbour s-wave: at most %.1e' % (abs(cD).str(8), up(abs(cS))))
if not bool(J0 > 0):
    refuse('J0 > 0 not proved')
if not bool(Delta < 1):
    refuse('Delta = %s is not below 1' % Delta.str(6))
if not bool(abs(cD) > 0):
    refuse('c_D = 0 possible')
print('RESULT program A: U=%g V=%g Gamma>=%.6f J0=%s Delta=%s F=%s c_D=%s' % (U, V, Gam, J0.str(8), Delta.str(7), F.str(7), abs(cD).str(7)))
