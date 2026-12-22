"""Kitaev's honeycomb model on small L x L tori from the free-fermion solution (Remark 7.10).
The parity rule is not quoted: a flux sector has its fermion vacuum among the spin states
iff its signs are consistent with every relation among D_x, W_p and the two loop operators in the group of Pauli products
(exact, F2 elimination with phases). This is the rule at J_x=J_y=0; no singular value vanishes for |J_x|+|J_y|<|J_z|, so it holds there.
Test: whole spectrum of the spin Hamiltonian on the 2x3 torus (12 spins, 4096 levels). Red control: the rule reversed.
Shares no code with honeycomb_fluxes_second.py."""
import itertools, sys
import numpy as np
# Pauli product i^p X^x Z^z on 2N spins: (x, z, p). Spin 2c = black spin of cell c, 2c+1 = white.
def mul(a, b): return (a[0]^b[0], a[1]^b[1], (a[2]+b[2]+2*bin(a[1]&b[0]).count("1"))%4)
def one(s, k): return {"x": (1<<s, 0, 0), "y": (1<<s, 1<<s, 1), "z": (0, 1<<s, 0)}[k]
def prod(ops):
    r = (0, 0, 0)
    for o in ops: r = mul(r, o)
    return r
class Torus:
    def __init__(s, L1, L2):
        s.L1, s.L2, s.N = L1, L2, L1*L2
        c = s.c = lambda i, j: (i%L1)+L1*(j%L2)
        s.cells = [(i, j) for j in range(L2) for i in range(L1)]
        lk = s.link = lambda k, i, j: mul(one(2*c(i, j), k), one(2*c(i+(k=="x"), j+(k=="y"))+1, k))
        D = [lk("z", i, j) for i, j in s.cells]
        W = []
        for i, j in s.cells:      # closed walk of six links; must equal the product of six spins in (7.13)
            w = prod([lk("x", i, j), lk("z", i+1, j), lk("y", i+1, j), lk("x", i, j+1), lk("z", i, j+1), lk("y", i, j)])
            f = prod([one(2*c(i, j), "z"), one(2*c(i+1, j), "x"), one(2*c(i+1, j)+1, "y"), one(2*c(i, j+1), "y"), one(2*c(i, j+1)+1, "x"), one(2*c(i+1, j+1)+1, "z")])
            assert w == f, (w, f); W.append(w)
        R = prod([o for i in range(L1) for o in (lk("x", i, 0), lk("z", i+1, 0))])
        C = prod([o for j in range(L2) for o in (lk("y", 0, j), lk("z", 0, j+1))])
        s.gens = D+W+[R, C]; n = 2*s.N
        rows = [(g[0]|(g[1]<<n), 1<<k) for k, g in enumerate(s.gens)]; s.rel = []; piv = {}
        for v, t in rows:
            while v:
                h = v.bit_length()
                if h not in piv: piv[h] = (v, t); break
                v ^= piv[h][0]; t ^= piv[h][1]
            else:
                S = [k for k in range(len(s.gens)) if t>>k&1]; q = prod([s.gens[k] for k in S]); assert q[:2] == (0, 0) and q[2]%2 == 0
                s.rel.append((S, 1-q[2]))
    def allowed(s, w, eta):
        val = [1]*s.N+list(w)+list(eta)
        return all(np.prod([val[k] for k in S]) == sg for S, sg in s.rel)
    def gauge(s, w, eta):         # signs ux, uy (uz = 1) with the given hexagon and loop signs
        L1, L2, c = s.L1, s.L2, s.c; ux = np.ones(s.N, int); uy = np.ones(s.N, int)
        # w(i,j) = ux(i,j) uy(i+1,j) ux(i,j+1) uy(i,j)
        for j in range(L2):       # first column of y links stays 1 except the last one (loop C)
            pass
        uy[c(0, L2-1)] = eta[1]; ux[c(L1-1, 0)] = eta[0]
        for j in range(L2-1):
            for i in range(L1): ux[c(i, j+1)] = w[c(i, j)]*ux[c(i, j)]*uy[c(i, j)]*uy[c(i+1, j)]
            r = np.prod([w[c(i, j)] for i in range(L1)])       # a row with an odd number of vortices changes the row loop
        for i in range(L1-1): uy[c(i+1, L2-1)] = w[c(i, L2-1)]*ux[c(i, L2-1)]*ux[c(i, 0)]*uy[c(i, L2-1)]
        for i, j in s.cells: assert ux[c(i, j)]*uy[c(i+1, j)]*ux[c(i, j+1)]*uy[c(i, j)] == w[c(i, j)]
        assert np.prod([ux[c(i, 0)] for i in range(L1)]) == eta[0] and np.prod([uy[c(0, j)] for j in range(L2)]) == eta[1]
        return ux, uy
    def sv(s, w, eta, Jx, Jy, Jz=1.0):
        ux, uy = s.gauge(w, eta); M = np.zeros((s.N, s.N)); c = s.c
        for i, j in s.cells:
            a = c(i, j); M[a, a] += Jz; M[a, c(i+1, j)] += Jx*ux[a]; M[a, c(i, j+1)] += Jy*uy[a]
        return np.linalg.svd(M, compute_uv=False)
    def sector(s, w, eta, Jx, Jy, flip=False):   # lowest physical energy, and whether it is the fermion vacuum
        e = s.sv(w, eta, Jx, Jy); ok = s.allowed(w, eta) != flip
        return (-e.sum() if ok else -e.sum()+2*e.min()), ok
ETA = list(itertools.product((1, -1), repeat=2))
def spin_test(Jx, Jy):
    T = Torus(2, 3); n = 12; dim = 1<<n; H = np.zeros((dim, dim)); idx = np.arange(dim); par = np.array([bin(k).count("1")%2 for k in idx])
    for i, j in T.cells:
        for k, J in (("x", Jx), ("y", Jy), ("z", 1.0)):
            x, z, p = T.link(k, i, j); H[idx^x, idx] -= J*np.real(1j**p)*(1-2*par[idx&z])
    ref = np.linalg.eigvalsh(H); out = []
    for flip in (False, True):
        lev = []
        for w in itertools.product((1, -1), repeat=6):
            if np.prod(w) < 0: continue
            for eta in ETA:
                e = T.sv(w, eta, Jx, Jy); ok = T.allowed(w, eta) != flip
                for occ in itertools.product((0, 1), repeat=6):
                    if (sum(occ)%2 == 0) == ok: lev.append(-e.sum()+2*np.dot(occ, e))
        lev = np.sort(lev); assert len(lev) == dim; out.append(abs(lev-ref).max())
    return out
bad = 0
for J in ((0.2, 0.2), (0.23, -0.11)):
    d = spin_test(*J); ok = d[0] < 1e-10 and d[1] > 1e-4; bad += not ok
    print(f"{'PASS' if ok else 'FAIL'} 2x3 torus, 4096 levels, Jx,Jy={J}: largest difference {d[0]:.1e}; rule reversed {d[1]:.1e}")
print("energies above the lowest vortex-free state, in units Jx^2Jy^2/Jz^3; all positions of two vortices, all loop signs")
for L in (5, 6, 7, 8, 9, 10):
    T = Torus(L, L)
    for lam, ay in ((0.05, 1.0), (0.1, 1.0), (0.2, 1.0), (0.1, 0.7), (0.2, 0.7)):
        if L > 8 and ay != 1.0: continue
        u = lam**4*ay**2; Jx, Jy = lam, lam*ay; free = [1]*T.N
        v = [T.sector(free, e, Jx, Jy) for e in ETA]; vac = sorted(E for E, ok in v if ok); E0 = vac[0]; best = (9e9,)
        for q in range(1, T.N):
            w = free[:]; w[0] = w[q] = -1
            for e in ETA:
                E, ok = T.sector(w, e, Jx, Jy); best = min(best, ((E-E0)/u, T.cells[q], ok))
        assert len(vac) == (2 if L%2 else 4) and min(E for E, ok in v) == E0
        print(f"L={L} lam={lam} ay={ay}: vacua {len(vac)}, splitting {(vac[-1]-E0)/u:.3g}, lowest pair {best[0]:.4f} at {best[1]}", flush=True)
        if L == 5 and lam == 0.2 and ay == 1.0: bad += not best[0] < -0.1
        if L >= 8: bad += not (best[0] > 0.24 and best[0] < 0.30)
print("RESULT", "ALL PASS" if not bad else f"{bad} FAILED")
