"""Program A for the molecule: three real orbitals, five Jahn-Teller modes, in units omega = 1.
 k = N_ph + g sum_mu x_mu Q_mu + (U-3J)/2 (N-3)^2 - 2J S^2 - (J/2) L^2,  x = b + b*,  U = u g^2, J = j g^2.
Phonon states with total number <= n, sparse matrices in the sectors (N_up, N_down). The spectral measures of the
words come from a block Krylov space of c*_{1,dn} f_- and c_{1,up} f_+. Floating point; used in no proof.
usage: molecule_a.py weak | strong | control"""
import itertools
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
import rows

r3 = np.sqrt(3)
LAM = [np.diag([1., -1, 0]), np.diag([-1/r3, -1/r3, 2/r3]), np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.]]),
       np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0.]]), np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0.]])]
C = np.zeros((6, 64, 64))                                   # c_p, p = a (up), a+3 (down)
for p in range(6):
    for s in range(64):
        if s >> p & 1:
            C[p, s ^ (1 << p), s] = (-1)**bin(s & ((1 << p)-1)).count('1')


def one(M):
    return sum(M[a, b]*(C[a].T@C[b]+C[a+3].T@C[b+3]) for a in range(3) for b in range(3))


N = one(np.eye(3))
Sp = sum(C[a].T@C[a+3] for a in range(3))
Sz = .5*sum(C[a].T@C[a]-C[a+3].T@C[a+3] for a in range(3))
S2 = Sz@Sz+.5*(Sp@Sp.T+Sp.T@Sp)
L2 = np.zeros((64, 64))
for a, b in ((0, 1), (0, 2), (1, 2)):
    M = np.zeros((3, 3))
    M[a, b], M[b, a] = 1, -1
    L2 -= one(M)@one(M)
Q = [one(m) for m in LAM]
SEC = {}
for s in range(64):
    SEC.setdefault((bin(s & 7).count('1'), bin(s >> 3).count('1')), []).append(s)
_ph = {}


def phonons(n):
    if n not in _ph:
        B = [t for t in itertools.product(range(n+1), repeat=5) if sum(t) <= n]
        ix = {t: i for i, t in enumerate(B)}
        X = []
        for m in range(5):
            r, c, v = [], [], []
            for t, i in ix.items():
                k = ix.get(t[:m]+(t[m]+1,)+t[m+1:])
                if k is not None:
                    r += [k, i]
                    c += [i, k]
                    v += [np.sqrt(t[m]+1)]*2
            X.append(sp.csr_matrix((v, (r, c)), shape=(len(B),)*2))
        _ph.clear()
        _ph[n] = X, sp.diags([float(sum(t)) for t in B]).tocsr(), len(B)
    return _ph[n]


def krylov(h, seeds, size=120):
    """Eigenvalues of h in the block Krylov space of the seeds and the components of the seeds."""
    B = np.empty((h.shape[0], size+len(seeds)), order='F')
    q = np.linalg.qr(np.array(seeds).T)[0]
    m = q.shape[1]
    B[:, :m] = q
    lo = 0
    while m < min(size, h.shape[0]):
        w = h@B[:, lo:m]
        for _ in range(2):
            w -= B[:, :m]@(B[:, :m].T@w)
        q, r = np.linalg.qr(w)
        q = q[:, np.abs(np.diag(r)) > 1e-9]
        if q.shape[1] == 0:
            break
        lo, m0 = m, m
        B[:, m0:m0+q.shape[1]] = q
        m = m0+q.shape[1]
    B = B[:, :m]
    T = B.T@np.column_stack([h@B[:, i] for i in range(m)])
    e, U = np.linalg.eigh(T)
    return e, [U.T@(B.T@s) for s in seeds]


def run(g, u, j, n):
    scale = g*g if g > 0 else 1.
    U, J = u*scale, j*scale
    X, NP, D = phonons(n)
    el = (U-3*J)/2*(N-3*np.eye(64))@(N-3*np.eye(64))-2*J*S2-J/2*L2
    H = {}

    def ham(s):
        if s not in H:
            ix = SEC[s]
            h = sp.kron(sp.csr_matrix(el[np.ix_(ix, ix)]), sp.identity(D))+sp.kron(sp.identity(len(ix)), NP)
            if g:
                for x, q in zip(X, Q):
                    h = h+g*sp.kron(sp.csr_matrix(q[np.ix_(ix, ix)]), x)
            H[s] = h.tocsr()
        return H[s]

    def low(s, k):
        h = ham(s)
        v0 = np.repeat(1.+.1*np.arange(len(SEC[s])), D)*np.tile(np.exp(-NP.diagonal()), len(SEC[s]))
        if h.shape[0] <= 400:
            e, v = np.linalg.eigh(h.toarray())
        else:
            e, v = sla.eigsh(h, k=k, which='SA', v0=v0, tol=1e-11)
        o = np.argsort(e)[:k]
        return e[o], v[:, o]

    def act(p, dagger, s, vec):
        d = 1 if dagger else -1
        t = (s[0]+d, s[1]) if p < 3 else (s[0], s[1]+d)
        m = (C[p].T if dagger else C[p])[np.ix_(SEC[t], SEC[s])]
        return t, (m@vec.reshape(len(SEC[s]), D)).reshape(-1)
    e2, v2 = low((1, 1), 2)
    e4, v4 = low((2, 2), 1)
    E0, fm, fp = e2[0], v2[:, 0], v4[:, 0]
    bare = np.linalg.eigvalsh(el[np.ix_(SEC[3, 0], SEC[3, 0])])[0]   # quartet: all Q_mu vanish
    empty = el[0, 0]                                                # no electrons: all Q_mu vanish
    e3, e1 = low((2, 1), 1)[0][0], low((1, 0), 1)[0][0]
    levels = [x-E0 for x in (e2[1], e3, bare, e1, empty)]
    t, v = act(3, 1, (1, 1), fm)
    t2, w = act(0, 0, (2, 2), fp)
    assert t == t2
    x3, (rv, rw) = krylov(ham(t), [v, w])
    t, z = act(3, 0, (1, 1), fm)
    x1, (rz,) = krylov(ham(t), [z])
    x3, x1 = x3-E0, x1-E0
    rho = rv*rw
    J0 = 12*np.sum(np.outer(rho, rho)/np.add.outer(x3, x3))
    x = np.concatenate([x3, x1])
    zeta = .5*np.concatenate([rw**2, -rz**2])
    Delta = 48*np.sum(np.outer(zeta, zeta)/np.add.outer(x, x))/J0
    Dop = sum(C[a+3]@C[a] for a in range(3))[np.ix_(SEC[1, 1], SEC[2, 2])]
    cphi = 2*abs(np.sum(fm.reshape(-1, D)*(Dop@fp.reshape(-1, D))))
    return dict(bind=(e3-E0)/scale, ph=e4[0]-E0, levels=[y/scale for y in levels], Delta=Delta, J0G=J0*scale, cPhi=cphi)


if __name__ == '__main__':
    sys.exit(rows.main(run, 'molecule_a', sys.argv))
