"""Third program: two molecules with real electrons and one bond, without the particle-hole mirror map of the paper.
Electron operators from Kronecker products, cut-off n <= 2 for EACH phonon mode, Kanamori form of the Coulomb part.
On the four states f_s x f_s' (s = 2 or 4 electrons) the matrix M = P T (k_1+k_2)^{-1} T P is computed by conjugate
gradients. Equations (7.6) to (7.8) say: J_0 = 2 |M(+-,-+)|, Delta = (M(+-,+-) - M(++,++)) / |M(+-,-+)|, M(++,++) = M(--,--).
The same numbers are then computed from the words (2.3) of ONE molecule with the same cut-off; the two results must agree
to 1e-6. The difference from Table 1 (below 1 per cent) is the effect of the small cut-off. Floating point; used in no proof."""
import sys
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla


def modes(n):
    z, a, one, out = sp.diags([1., -1.]), sp.csr_matrix([[0, 1.], [0, 0]]), sp.identity(2), []
    for p in range(n):
        m = sp.identity(1)
        for q in range(n):
            m = sp.kron(m, z if q < p else a if q == p else one)
        out.append(m.tocsr())
    return out


c = modes(6)                                             # up = 2a, down = 2a+1
cd = [x.T.tocsr() for x in c]
n = [cd[i]@c[i] for i in range(6)]
hop = lambda a, b: cd[2*a]@c[2*b]+cd[2*a+1]@c[2*b+1]
quad = [hop(0, 1)+hop(1, 0), hop(0, 2)+hop(2, 0), hop(1, 2)+hop(2, 1), hop(0, 0)-hop(1, 1), (2*hop(2, 2)-hop(0, 0)-hop(1, 1))/np.sqrt(3)]


def coulomb(U, J):
    H = 0*sp.identity(64)
    for a in range(3):
        H = H+U*n[2*a]@n[2*a+1]
        for b in range(3):
            if a != b:
                H = H+(U-2*J)*n[2*a]@n[2*b+1]-J*cd[2*a]@c[2*a+1]@cd[2*b+1]@c[2*b]+J*cd[2*a]@cd[2*a+1]@c[2*b+1]@c[2*b]
            if a < b:
                H = H+(U-3*J)*(n[2*a]@n[2*b]+n[2*a+1]@n[2*b+1])
    return H-(2.5*U-5*J)*sum(n)


def pair(g, u, j, cut):
    D = (cut+1)**5
    b = sp.diags(np.sqrt(np.arange(1, cut+1)), 1)

    def ph(op, m):
        r = sp.identity(1)
        for i in range(5):
            r = sp.kron(r, op if i == m else sp.identity(cut+1))
        return r.tocsr()
    H = sp.kron(coulomb(u*g*g, j*g*g), sp.identity(D))
    for m in range(5):
        H = H+sp.kron(sp.identity(64), ph(b.T@b, m))+g*sp.kron(quad[m], ph(b+b.T, m))
    H = H.tocsr()
    Nu, Nd = (np.rint(sum(n[2*a+s] for a in range(3)).diagonal()).astype(int) for s in (0, 1))
    S = {}

    def sec(s):
        if s not in S:
            ix = np.concatenate([np.arange(i*D, (i+1)*D) for i in range(64) if (Nu[i], Nd[i]) == s])
            S[s] = ix, H[ix][:, ix].tocsr()
        return S[s]
    f = {}
    for s, k in ((-1, (1, 1)), (1, (2, 2))):
        h = sec(k)[1]
        e, v = sla.eigsh(h, k=1, which='SA', v0=np.random.default_rng(3).normal(size=h.shape[0]), ncv=40, tol=1e-11)
        f[s] = e.min(), v[:, np.argmin(e)], k
    E0 = f[-1][0]
    L = {(p, x): sp.kron(cd[p] if x else c[p], sp.identity(D)).tocsr() for p in range(6) for x in (0, 1)}

    def act(p, x, s):
        k, e = f[s][2], (1 if x else -1)
        t = (k[0]+e, k[1]) if p % 2 == 0 else (k[0], k[1]+e)
        return t, L[p, x][sec(t)[0]][:, sec(k)[0]]@f[s][1]

    def image(s, r):                                     # T (f_s x f_r); c*_2 c_1 = - c_1 c*_2
        out = {}
        for p in range(6):
            (t1, v1), (t2, v2) = act(p, 1, s), act(p, 0, r)
            out.setdefault((t1, t2), []).append((-v1, v2))
            (t1, v1), (t2, v2) = act(p, 0, s), act(p, 1, r)
            out.setdefault((t1, t2), []).append((v1, v2))
        return out

    def solve(t, lst):
        h1, h2 = sec(t[0])[1], sec(t[1])[1]
        R = sum(np.outer(a, b) for a, b in lst)
        X, Z, r = np.zeros_like(R), R.copy(), np.vdot(R, R)
        for _ in range(600):
            Y = h1@Z+(h2@Z.T).T-2*E0*Z
            al = r/np.vdot(Z, Y)
            X += al*Z
            R = R-al*Y
            r, old = np.vdot(R, R), r
            if r < 1e-18:
                break
            Z = R+(r/old)*Z
        return X
    F = {(a, b): image(a, b) for a in (-1, 1) for b in (-1, 1)}
    M = {}
    for i in F:
        for t, l in F[i].items():
            X = solve(t, l)
            for k in F:
                if t in F[k]:
                    M[i, k] = M.get((i, k), 0)+sum(a@X@b for a, b in F[k][t])
    off, pp, mm, pm = M[(1, -1), (-1, 1)], M[(1, 1), (1, 1)], M[(-1, -1), (-1, -1)], M[(1, -1), (1, -1)]
    # The same from the words of one molecule: int (x, e^{-sh} y)(q, e^{-sh'} w) ds = (x, X q) with h X + X h' = y w^T.
    # A cut-off for each mode breaks the rotation symmetry a little, so all pairs of orbitals are summed.
    u, v, z = ([act(2*a+q, x, r) for a in range(3)] for q, x, r in ((0, 0, 1), (1, 1, -1), (0, 0, -1)))   # c_up f_+, c*_dn f_-, c_up f_-
    I0 = D = 0.
    for a in range(3):
        X = solve((v[a][0],)*2, [(v[a][1], v[a][1])])
        I0 += 4*sum(y@X@y for _, y in u)
        for l, r, sign in ((u, u, 1), (u, z, -2), (z, z, 1)):
            X = solve((l[a][0], r[a][0]), [(l[a][1], r[a][1])])
            D += 4*sign*sum(l[k][1]@X@r[k][1] for k in range(3))
    D /= I0
    return 2*abs(off)*g*g, (pm-pp)/abs(off), abs(pp/mm-1), I0*g*g, D


bad = 0
part = int(sys.argv[1]) if len(sys.argv) > 1 else 0      # 0: both lines; k: only line k
CASES = ((.1, 0, 0, (.82536, .59269)), (.1, 3, .5, (2.24278, .83542)))
for g, u, j, table in CASES[part-1:part] if part else CASES:
    J0, Delta, diff, I0, D = pair(g, u, j, 2)
    same = abs(J0/I0-1) < 1e-6 and abs(Delta/D-1) < 1e-6 and diff < 1e-6
    near = abs(J0/table[0]-1) < 1e-2 and abs(Delta/table[1]-1) < 1e-2
    bad += not (same and near)
    print(f'g/omega={g} U={u}G J={j}G  two molecules: J0G={J0:.5f} Delta={Delta:.5f}   words of one molecule, same cut-off: J0G={I0:.5f} Delta={D:.5f}')
    print(f'  equal within 1e-6: {"yes" if same else "NO"}   Table 1: J0G={table[0]} Delta={table[1]}, within 1 per cent: {"yes" if near else "NO"}', flush=True)
print(f'RESULT two_molecules{f" part {part}" if part else ""}: the exchange matrix of two molecules agrees with the words of one molecule; failures {int(bad)}')
sys.exit(int(bad))
