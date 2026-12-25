"""Toy for Section 5: Z_3 gluon field on 2 spatial sites, one staggered quark, 4 time steps, temporal gauge except the last time link;
sum over all 59049 fields (floating point; this does not verify the proofs). Checks (3.12), (3.13) and identity (5.2) for b = 1 and b = 2 with
the quark determinant. For Z_3 the factor det V of the last time link is not 1 and is kept. Usage: python one_step_toy.py [seed]"""
import itertools, sys
import numpy as np
np.seterr(all="ignore")
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
n = 3; om = np.exp(2j * np.pi / n); beta, gam, m = 1.3, .7, .2
S = np.array(list(itertools.product(range(n), repeat=2))); idx = {tuple(g): i for i, g in enumerate(S)}
eps = np.diag([1., -1.]).astype(complex); Z = np.zeros((2, 2)); I4 = np.eye(4); det = np.linalg.det
def Dsp(g):
    M = np.zeros((2, 2), complex)
    for x in range(2): y = 1 - x; M[x, y] += .5 * om ** g[x]; M[y, x] -= .5 * om ** (-g[x])
    return M
Q = np.array([np.block([[-2 * eps @ (m * np.eye(2) + Dsp(g)), eps], [eps, Z]]) for g in S]); Qi = np.linalg.inv(Q)
Vs = np.array([np.kron(np.eye(2), np.diag([om ** (-v[0]), om ** (-v[1])])) for v in S]); dV = np.array([om ** (v[0] + v[1]) for v in S])
g0 = np.block([[Z, eps], [-eps, Z]]); g0i = np.linalg.inv(g0)
k1 = np.array([[np.exp(beta * np.cos(2 * np.pi * (a - b) / n)) for b in range(n)] for a in range(n)]); k2 = np.kron(k1, k1)
phi = np.array([np.exp(gam * np.cos(2 * np.pi * (g[0] + g[1]) / n)) for g in S])
rot = np.array([[idx[((v[0] + g[0] - v[1]) % n, (v[1] + g[1] - v[0]) % n)] for g in S] for v in S])      # V U V^*
rep = np.array([[idx[(a, g[1])] for a in range(n)] for g in S])                                           # link 0 of a slice replaced by a
K = I4 + .4 * (rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))); Ks = g0 @ K.conj().T @ g0i; Ksi = np.linalg.inv(Ks)
coef = {b: (rng.normal(size=(9, 9, 3)), rng.normal(size=n), rng.normal(size=(n, 3))) for b in (1, 2)}      # h(U_0, U_1, other link of slice b), gamma, c
e_real = e_im = e_conj = e_refl = 0.; dmin, dmax, tot = 9e9, 0., 0.; L = {1: 0., 2: 0.}; R = {1: 0., 2: 0.}
rest = np.array(list(itertools.product(range(9), repeat=3)))                                              # U_2, U_3, V_3
for u0 in range(9):
    for u1 in range(9):
        U2, U3, V = rest.T; U0 = np.full(len(rest), u0); U1 = np.full(len(rest), u1); U = {0: U0, 1: U1, 2: U2, 3: U3}
        Mon = Q[U0] @ Vs[V] @ Q[U3] @ Q[U2] @ Q[U1]; d0 = det(I4 + Mon); D = dV[V] * d0                    # based at the middle of step (0,1)
        ex = lambda KK: det(I4 + Mon @ KK) / d0
        e_im = max(e_im, abs(D.imag).max()); dmin = min(dmin, D.real.min()); dmax = max(dmax, D.real.max()); eK = ex(K)
        e_conj = max(e_conj, abs(eK.conj() - det(Ks) * ex(Ksi)).max() / abs(eK).max())
        MT = Q[U1] @ Q[U2] @ Q[U3] @ Vs[V].conj().transpose(0, 2, 1) @ Q[U0]                               # reflected field
        e_refl = max(e_refl, abs(det(I4 + MT @ K) / det(I4 + MT) - ex(K.conj().T).conj()).max() / abs(eK).max())
        wt = phi[U0] * phi[U1] * phi[U2] * phi[U3] * k2[U0, U1] * k2[U1, U2] * k2[U2, U3] * k2[U3, rot[V, U0]] * D.real; tot += wt.sum()
        for b in (1, 2):
            h0, ga, c = coef[b]; cur = U[b]; off = S[cur][:, 1]; v = S[cur][:, 0]; y = S[U[b + 1]][:, 0]; pv = S[U[b - 1]][:, 0]
            h = h0[u0, u1 if b == 2 else 0, off]; g = lambda a: phi[rep[cur, a]] * k1[pv, a]; J = 0
            for a in range(n):
                ua = rep[cur, a]; Kb = Qi[U1] @ Q[ua] if b == 1 else Qi[U1] @ Qi[U2] @ Q[ua] @ Q[U1]
                J = J + g(np.full(len(rest), a)) * c[a, off] * ex(Kb @ K)
            L[b] += (wt * J * h * ga[v] / g(v)).sum(); R[b] += (wt * h * c[v, off] * (k1 @ ga)[y] / k1[v, y] * eK).sum()
res = [("imaginary part of det(D+m), relative", e_im / dmax), ("(3.12) complex conjugation", e_conj), ("(3.13) reflection", e_refl)]
res += [(f"identity (5.2), b={b}, relative error (both sides have modulus {abs(R[b]/tot):.2f})", abs(L[b] - R[b]) / abs(R[b])) for b in (1, 2)]
for a, e in res: print(f"{a}: {e:.1e}")
print(f"smallest / largest determinant: {dmin/dmax:.1e}"); bad = [a for a, e in res if not e < 1e-9]
print("RESULT ok" if not bad and dmin > 0 else "RESULT FAIL " + "; ".join(bad))
