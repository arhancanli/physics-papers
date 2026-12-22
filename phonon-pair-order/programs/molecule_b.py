"""Program B for the molecule, written separately from program A (common: only rows.py).
The Coulomb part is typed orbital by orbital (Kanamori form: U, U-2J, U-3J, spin flip, pair hopping) with the chemical
potential of half filling; the electron operators are Kronecker products; the Hamiltonian is applied without storing it;
the words come from three-term Lanczos recursions and the polarisation identity, and the states with 5 electrons are
used where program A uses those with 1 electron. Units omega = 1. Floating point; used in no proof.
usage: molecule_b.py weak | strong | control"""
import itertools
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
import rows

one, sgn, low = np.eye(2), np.diag([1., -1]), np.array([[0, 1.], [0, 0]])


def mode(k):
    M = np.array([[1.]])
    for i in range(6):
        M = np.kron(M, sgn if i < k else low if i == k else one)
    return M


up, dn = [mode(a) for a in range(3)], [mode(3+a) for a in range(3)]
nu, nd = sum(x.T@x for x in up), sum(x.T@x for x in dn)
s3 = 3**-.5
SHAPES = [[[0, 1, 0], [1, 0, 0], [0, 0, 0]], [[0, 0, 1], [0, 0, 0], [1, 0, 0]], [[0, 0, 0], [0, 0, 1], [0, 1, 0]],
          [[1, 0, 0], [0, -1, 0], [0, 0, 0]], [[s3, 0, 0], [0, s3, 0], [0, 0, -2*s3]]]
QUAD = [sum(L[a][b]*(up[a].T@up[b]+dn[a].T@dn[b]) for a in range(3) for b in range(3)) for L in SHAPES]


def kanamori(U, J):
    n, H = [x.T@x for x in up+dn], np.zeros((64, 64))
    for a in range(3):
        H += U*n[a]@n[3+a]
        for b in range(3):
            if a != b:
                H += (U-2*J)*n[a]@n[3+b]-J*up[a].T@dn[a]@dn[b].T@up[b]+J*up[a].T@dn[a].T@dn[b]@up[b]
            if a < b:
                H += (U-3*J)*(n[a]@n[b]+n[3+a]@n[3+b])
    return H-(5*U-10*J)/2*(nu+nd)


def sector(s):
    return [i for i in range(64) if round(nu[i, i]) == s[0] and round(nd[i, i]) == s[1]]


class Phonons:
    def __init__(self, n):
        st = [t for t in itertools.product(range(n+1), repeat=5) if sum(t) <= n]
        ix = {t: i for i, t in enumerate(st)}
        self.x = []
        for m in range(5):
            up_, val = [], []
            for t in st:
                if sum(t) < n:
                    q = list(t)
                    q[m] += 1
                    up_.append((ix[t], ix[tuple(q)]))
                    val.append((t[m]+1)**.5)
            i, k = np.array(up_).T
            A = sp.csr_matrix((val, (i, k)), shape=(len(st),)*2)
            self.x.append((A+A.T).tocsr())
        self.n = np.array([sum(t) for t in st], float)


_c = {}


def recursion(mv, v, steps=90):
    n0 = v@v
    if n0 < 1e-26:
        return np.zeros(1), np.zeros(1)
    q, p, b, al, be = v/n0**.5, 0*v, 0., [], []
    for _ in range(steps):
        w = mv(q)-b*p
        a = w@q
        w -= a*q
        b = np.linalg.norm(w)
        al.append(a)
        be.append(b)
        if b < 1e-9:
            break
        p, q = q, w/b
    e, V = np.linalg.eigh(np.diag(al)+np.diag(be[:len(al)-1], 1)+np.diag(be[:len(al)-1], -1))
    return e, n0*V[0]**2


def integral(e, w, f=None, x=None):
    if f is None:
        f, x = e, w
    return float(w@(1/(e[:, None]+f[None]))@x)


def run(g, u, j, n):
    if n not in _c:
        _c.clear()
        _c[n] = Phonons(n)
    ph, scale = _c[n], (g*g if g > 0 else 1.)
    W = kanamori(u*scale, j*scale)

    def ham(s):
        ix = sector(s)
        w, qs, ne, np_ = W[np.ix_(ix, ix)], [g*q[np.ix_(ix, ix)] for q in QUAD], len(ix), len(ph.n)

        def mv(v):
            v = v.reshape(np_, ne)
            out = v*ph.n[:, None]+v@w
            for x, q in zip(ph.x, qs):
                out += x@(v@q)
            return out.ravel()
        return mv, ne*np_, ne

    def ground(s, k):
        mv, D, ne = ham(s)
        if D <= 400:
            e, v = np.linalg.eigh(np.array([mv(c) for c in np.eye(D)]))
            return e[:k], v[:, 0]
        v0 = np.random.default_rng(1).normal(size=D)*np.repeat(np.exp(-ph.n), ne)
        e, v = sla.eigsh(sla.LinearOperator((D, D), matvec=mv, dtype=float), k=k, which='SA', v0=v0, tol=1e-11, ncv=24)
        o = np.argsort(e)
        return e[o], v[:, o[0]]

    def act(op, v, a, b):
        ia, ib = sector(a), sector(b)
        return (v.reshape(len(ph.n), len(ia))@op[np.ix_(ib, ia)].T).ravel()
    (E2, fm), (E4, fp) = ground((1, 1), 2), ground((2, 2), 1)
    E0 = E2[0]
    E3, E1 = ground((1, 2), 1)[0][0], ground((2, 3), 1)[0][0]
    quartet, full = W[sector((0, 3))[0], sector((0, 3))[0]], W[-1, -1]    # the vibrations do not act on these states
    levels = [x-E0 for x in (E2[1], E3, quartet, E1, full)]
    m3, m5 = ham((1, 2))[0], ham((2, 3))[0]
    a3, a5 = (lambda v: m3(v)-E0*v), (lambda v: m5(v)-E0*v)
    v, w = act(dn[0].T, fm, (1, 1), (1, 2)), act(up[0], fp, (2, 2), (1, 2))
    w = w*np.sign(w@v)
    (ep, wp), (em, wm) = recursion(a3, w+v), recursion(a3, w-v)
    J0 = 12*integral(np.r_[ep, em], np.r_[wp, -wm]/4)
    e3, w3 = recursion(a3, v)
    e5, w5 = recursion(a5, act(dn[0].T, fp, (2, 2), (2, 3)))
    Delta = 12*(integral(e3, w3)-2*integral(e3, w3, e5, w5)+integral(e5, w5))/J0
    pair = sum(dn[a]@up[a] for a in range(3))
    cphi = 2*abs(fm@act(pair, fp, (2, 2), (1, 1)))
    return dict(bind=(E3-E0)/scale, ph=E4[0]-E0, levels=[y/scale for y in levels], Delta=Delta, J0G=J0*scale, cPhi=cphi)


if __name__ == '__main__':
    sys.exit(rows.main(run, 'molecule_b', sys.argv))
