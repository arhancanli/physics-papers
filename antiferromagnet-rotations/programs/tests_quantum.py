# Tests by exact diagonalisation in floating point.  They are attempts to refute the statements, not parts of a proof.
# Lattices: ring of 4 sites, and the 2 x 2 torus in which neighbours are joined by two bonds (Theorem 1.2, Lemma 4.2 and their proofs hold there too).
# Lemma 5.1 and (7.10) are proved for 2d DIFFERENT neighbours, not for the 2 x 2 torus: where j or j_0 is used on it, no theorem stands behind the comparison.
import sys, resource
import numpy as np
rng = np.random.default_rng(20261223)
LIMIT = 600e6 * (1 if sys.platform == "darwin" else 1/1024)
bad = []
def check(name, good):
    if not good: bad.append(name)
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss > LIMIT: print("too much memory"); sys.exit(1)
    return "ok" if good else "VIOLATED"
one = np.eye(3)
def spin(S):
    m = np.arange(S, -S - 1, -1); r = np.diag(np.sqrt(S*(S+1) - m[1:]*(m[1:] + 1)), 1)
    return [(r + r.T)/2 + 0j, (r - r.T)/2j, np.diag(m) + 0j]
def rotation(proper=True):
    q, r = np.linalg.qr(rng.normal(size=(3, 3))); q = q*np.sign(np.diag(r))
    return q*np.linalg.det(q) if proper else q
RING = [(0, 1), (1, 2), (2, 3), (3, 0)]; SGN4 = (1, -1, 1, -1)
TORUS = [(0, 2), (2, 0), (1, 3), (3, 1), (0, 1), (1, 0), (2, 3), (3, 2)]; SGN22 = (1, -1, -1, 1)      # site = 2 i + k; first four bonds: direction 1
class System:
    def __init__(self, S, bonds, sgn):
        self.S, self.bonds, self.sgn, D, s = S, bonds, sgn, int(2*S + 1), spin(S)
        self.n = [[sgn[x]*np.kron(np.kron(np.eye(D**x), a), np.eye(D**(3 - x))) for a in s] for x in range(4)]
        self.pair = [[[self.n[x][a] @ self.n[y][b] for b in range(3)] for a in range(3)] for x, y in bonds]
        self.dim = D**4
    def H(self, R, h=None):          # H_R, or K(R,h) - d V S(S+1) if h is given
        M = np.zeros((self.dim, self.dim), complex)
        for i, (x, y) in enumerate(self.bonds):
            for a in range(3):
                for b in range(3):
                    if R[i][a, b] != 0: M -= R[i][a, b]*self.pair[i][a][b]
            if h is not None:
                M += .5*h[i] @ h[i]*np.eye(self.dim)
                hr = R[i].T @ h[i]
                for a in range(3): M += -h[i][a]*self.n[x][a] + hr[a]*self.n[y][a]
        return M
    def laplace(self, R):
        D = np.zeros((12, 12))
        for (x, y), r in zip(self.bonds, R):
            D[3*x:3*x+3, 3*x:3*x+3] += one; D[3*y:3*y+3, 3*y:3*y+3] += one
            D[3*x:3*x+3, 3*y:3*y+3] -= r; D[3*y:3*y+3, 3*x:3*x+3] -= r.T
        return D
low = lambda M: np.linalg.eigvalsh(M)[0]
def fun(M, f): l, V = np.linalg.eigh(M); return (V*f(l)) @ V.T

# 1. Lemma 3.1 / Theorem 1.2: k(R,h) >= k(1,0); random fields, and descent in (R,h)
for name, bonds, sgn in (("ring 4", RING, SGN4), ("torus 2x2", TORUS, SGN22)):
    for S in (.5, 1):
        s = System(S, bonds, sgn); nb = len(bonds); E1 = low(s.H([one]*nb)); gap = 1e9; m = 40 if S == .5 else 12
        for _ in range(m): gap = min(gap, low(s.H([rotation(False) for _ in bonds], rng.normal(size=(nb, 3))*rng.uniform(0, 2))) - E1)
        ends = []
        for _ in range(6 if S == .5 else 3):
            R = [rotation() for _ in bonds]; h = rng.normal(size=(nb, 3))
            for _ in range(150):
                e, U = np.linalg.eigh(s.H(R, h)); psi = U[:, 0]
                m1 = np.array([[(psi.conj() @ (o @ psi)).real for o in s.n[x]] for x in range(4)])
                for i, (x, y) in enumerate(bonds):
                    T = np.array([[(psi.conj() @ (s.pair[i][a][b] @ psi)).real for b in range(3)] for a in range(3)]) - np.outer(m1[x], m1[y])
                    u, _, v = np.linalg.svd(T + 1e-13*rng.normal(size=(3, 3))); R[i] = u @ v; h[i] = m1[x] - R[i] @ m1[y]
            ends.append(low(s.H(R, h)) - E1); gap = min(gap, ends[-1])
        print(f"1. {name} S={S}: smallest k(R,h)-k(1,0) over {m} random fields and {len(ends)} descents: {gap:.2e}; largest end of a descent {max(ends):.1e}  {check('1', gap > -1e-9)}", flush=True)

# 2. The generator: G n = -Gamma n, the bond law, the Casimir operator, the star eigenvalue
s = System(1, RING, SGN4); A = rng.normal(size=(12, 12)); m = A @ A.T
for x, y in RING: m[3*x:3*x+3, 3*y:3*y+3] = 0; m[3*y:3*y+3, 3*x:3*x+3] = 0
nn = [s.n[x][a] for x in range(4) for a in range(3)]; ad = lambda X, Y: X @ Y - Y @ X
def G(X):
    c = [ad(b, X) for b in nn]; out = 0
    for u in range(12): out = out + ad(nn[u], sum(m[u, v]*c[v] for v in range(12)))
    return -out/8
gam = lambda x: (np.trace(m[3*x:3*x+3, 3*x:3*x+3])*one - m[3*x:3*x+3, 3*x:3*x+3])/8
e1 = max(np.abs(G(s.n[0][a]) + sum(gam(0)[a, b]*s.n[0][b] for b in range(3))).max() for a in range(3))
R = rotation(False); X = sum(R[a, b]*s.pair[0][a][b] for a in range(3) for b in range(3)); GR = gam(0) @ R + R @ gam(1)
e2 = np.abs(G(X) + sum(GR[a, b]*s.pair[0][a][b] for a in range(3) for b in range(3))).max()
print(f"2. S=1 ring 4: |G n + Gamma n| = {e1:.0e}, bond law {e2:.0e}  {check('2', max(e1, e2) < 1e-10)}")
def top(S, J): a, b = spin(S), spin(J); return np.linalg.eigvalsh(sum(np.kron(a[i], b[i]) for i in (0, 1)))[-1]
v = [(d, S, top(S, 2*d*S), 2*d*S*S + S/2) for d in (2, 3) for S in (.5, 1, 1.5)]
print("2. largest eigenvalue of S1 J1 + S2 J2 against j:", ", ".join(f"d={d} S={S}: {t:.3f} <= {j}" for d, S, t, j in v), check("2b", all(t <= j for _, _, t, j in v)))

# 3. The whole measurement protocol, simulated in rounds with exact kernels, against formula (4.8) with the choice of Section 5
A, B = np.diag([1., -1, -1]), np.diag([-1., 1, -1]); half = [one, A, one, A, one, B, one, B]     # one of the two bonds of each pair is turned
def protocol(S, rounds, leave_out_P=False, turned=False):
    s = System(S, TORUS, SGN22); nn = [s.n[x][a] for x in range(4) for a in range(3)]; ep = np.diag(np.repeat(SGN22, 3)).astype(float)
    R = half if turned else ROT; H = s.H(R); E1 = low(s.H([one]*8)); E, U = np.linalg.eigh(H); rho0 = np.outer(U[:, 0], U[:, 0].conj())
    D = s.laplace(R); W = np.eye(12) if turned else np.diag(np.repeat([1., .9, .8, .95], 3)); r = np.linalg.inv(np.linalg.cholesky(D)); W *= .999/np.linalg.eigvalsh(r @ W @ r.T)[-1]
    j = 2/3*S*(4*S + 1) if turned else 4*S*S + S/2; mu = np.sqrt(j)/2; smax = .6; ds = smax/rounds; V, P, plan = np.eye(12), np.eye(12), []
    def coeff(sig, V, P):
        I = np.linalg.inv(D - sig*W); om = fun((I + ep @ I @ ep)/2, lambda l: l**-.5); l, Q = np.linalg.eigh(om)
        Z = Q @ ((Q.T @ W @ Q)/(l[:, None] + l[None, :])) @ Q.T; Dm = P.T @ Z @ P/mu; g = np.zeros((12, 12))
        for x in range(4): b = Dm[3*x:3*x+3, 3*x:3*x+3]; g[3*x:3*x+3, 3*x:3*x+3] = (np.trace(b)*one - b)/8
        return Z, V @ I @ om @ Z, Dm, g
    for k in range(rounds):          # midpoint rule; sigma grows, time runs backwards
        Z, T, Dm, g = coeff(k*ds, V, P); Vm, Pm = V - T*ds/2, P - P @ g*ds/2
        Z, T, Dm, g = coeff((k + .5)*ds, Vm, Pm); plan.append((Z, T, (Dm + Dm.T)/2, Pm)); V = V - T*ds; P = P - Pm @ g*ds
    rho, A, B, formula, casimir = rho0.copy(), [np.zeros_like(rho0) for _ in range(12)], np.zeros_like(rho0), 0., 0.
    for Z, T, Dm, Pm in plan[::-1]:
        C = np.array([[np.trace(rho @ a @ b).real for b in nn] for a in nn]); C = (C + C.T)/2
        casimir = max(casimir, max(abs(np.trace(C[3*x:3*x+3, 3*x:3*x+3]) - S*(S+1)) for x in range(4)))
        Y = C if leave_out_P else Pm @ C @ Pm.T; formula += ds*(.5*np.trace(W @ Y) - mu/2*np.trace(Z))
        h = fun(Dm, lambda l: l**.5)*np.sqrt(ds); c = (T if leave_out_P else T @ Pm) @ fun(Dm, lambda l: l**-.5)*np.sqrt(ds)
        for i in range(12):          # Gaussian measurement of X = sum_u h_iu n_u; outcome z; f changes by c_i z
            a, Q = np.linalg.eigh(sum(h[i, u]*nn[u] for u in range(12))); mean = (a[:, None] + a[None, :])/2; k0 = np.exp(-(a[:, None] - a[None, :])**2/8)
            to = lambda M: Q.conj().T @ M @ Q; back = lambda M: Q @ M @ Q.conj().T
            r0 = to(rho)*k0; A0 = [to(M)*k0 for M in A]; Dc = D @ c[:, i]
            B = back(to(B)*k0 + 2*sum(Dc[u]*A0[u] for u in range(12))*mean + (c[:, i] @ Dc)*r0*(1 + mean**2))
            A = [back(A0[u] + c[u, i]*r0*mean) for u in range(12)]; rho = back(r0)
    actual = sum(np.trace(A[u] @ sum(D[u, v]*nn[v] for v in range(12))).real for u in range(12)) - np.trace(B).real/2
    dist = np.trace(rho @ H).real - E[0]; bound = j/8*ds*sum(np.trace(p[2]) for p in plan) if not turned else ds/8*sum((8*S*S + S)*p[2][3*x, 3*x] + S*p[2][3*x+2, 3*x+2] for p in plan for x in range(4))
    if turned: check('order', all(p[2][3*x+2, 3*x+2] <= p[2][3*x, 3*x] + 1e-12 and abs(p[2][3*x, 3*x] - p[2][3*x+1, 3*x+1]) < 1e-12 for p in plan for x in range(4)))
    gd = np.trace(rho @ H).real - actual - E1
    return actual, formula, dist, bound, gd, casimir, E[0] - E1
ROT = [rotation() for _ in range(8)]
for S, N in ((.5, (15, 30, 60)), (1, (12, 24))):
    diffs = []
    for n in N:
        a, f, di, bo, gd, ca, de = protocol(S, n); diffs.append(abs(a - f))
        print(f"3. S={S} {n} rounds: <f,Dn>-<f,Df>/2 = {a:.6f}, formula {f:.6f}, difference {a-f:.1e}; disturbance {di:.4f} <= {bo:.4f}; |tr C_xx-S(S+1)| {ca:.0e}; E(R)-E(1) = {de:.3f}  {check('3', di <= bo and gd >= 0 and ca < 1e-10 and abs(a-f) < 1e-3)}", flush=True)
    check("3 convergence", diffs[-1] < .7*diffs[0])
for S, N in ((.5, (15, 30, 60)), (1, (12, 24, 48))):
    diffs = []
    for n in N:
        a, f, di, bo, gd, ca, de = protocol(S, n, turned=True); diffs.append(abs(a - f))
        print(f"3. half turns S={S} {n} rounds: difference from the formula {a-f:.1e}; disturbance {di:.4f} <= {bo:.4f} (7.10); E(R)-E(1) = {de:.3f}  {check('3 half', di <= bo and gd >= 0 and ca < 1e-10)}", flush=True)
    r1, r2 = abs(2*diffs[1] - diffs[0]), abs(2*diffs[2] - diffs[1])      # the 12 measurements of a round do not commute and are done in a fixed order: the error is c/N + O(1/N^2), extrapolation must remove it to second order (README)
    print(f"3. half turns S={S}: extrapolated to infinitely many rounds the difference is {r1:.1e}, then {r2:.1e} (second order: a factor of about 4)  {check('3 half convergence', r2 < .3*diffs[2] and r1/r2 > 3)}")
a, f, *_ = protocol(.5, 30, True); print(f"3. control, propagator P left out: difference {a-f:.1e}, must be large  {check('3 control', abs(a-f) > .02)}")

# 4. The inequality of Theorem 1.3 with exact traces, and the half turns of Theorem 1.1 at L = 2
def lower(S, D, W, s):
    j = 4*S*S + S/2; p = 1.5/np.sqrt(j); phi = fun(D, lambda l: (4/(l*(8 - l)))**.5)
    return S*(S+1)/2*(1 - (1-s)**(p+1))/(p+1)*np.trace(W)/3 - np.sqrt(j)/2*(1 - np.sqrt(1-s))*np.trace(W @ phi)
def upper(S, R, e):                  # (e/6) sum |O_x - R_b O_y|^2 minimised by sweeps
    best = 1e9
    for _ in range(12):
        O = [rotation() for _ in range(4)]
        for _ in range(200):
            for x in range(4):
                M = sum(r @ O[y] for (a, y), r in zip(TORUS, R) if a == x) + sum(r.T @ O[a] for (a, y), r in zip(TORUS, R) if y == x)
                u, _, v = np.linalg.svd(M); O[x] = u @ np.diag([1, 1, np.linalg.det(u @ v)]) @ v
        best = min(best, e/6*sum(((O[x] - r @ O[y])**2).sum() for (x, y), r in zip(TORUS, R)))
    return best
def closed(S, L=2, Y=.6966020):      # right side of Theorem 1.1 for d = 2
    j = 2/3*S*(4*S + 1); nu = 1.5*np.sqrt(j)*Y/(S*(S+1)); u = 2 - 2*np.cos(np.pi/L); return S*(S+1)/2*(1 - nu)**2*(1 - (1 + nu)*u*Y/np.sqrt(j))*u*L*L if nu < 1 else 0
for S in (.5, 1, 1.5):
    s = System(S, TORUS, SGN22); E1 = low(s.H([one]*8)); worst, wu = 0, 0
    for _ in range(12 if S < 1.5 else 4):
        R = [rotation() for _ in range(8)]; dE = low(s.H(R)) - E1; D = s.laplace(R); W = np.eye(12)*low(D)*.9999
        worst = max(worst, max(lower(S, D, W, t) for t in np.linspace(.05, .95, 19))/dE); wu = max(wu, dE/upper(S, R, -E1/8))
    dE = low(s.H(half)) - E1
    print(f"4. torus 2x2 S={S}: lower bound at most {worst:.3f} of E(R)-E(1), E(R)-E(1) at most {wu:.3f} of the upper bound; half turns: E(R)-E(1) = {dE:.4f}, right side of Theorem 1.1 {closed(S):.3f}  {check('4', worst <= 1 and wu <= 1 and dE >= closed(S))}", flush=True)
print("RESULT", "ok" if not bad else "FAILED " + " ".join(bad)); sys.exit(1 if bad else 0)
