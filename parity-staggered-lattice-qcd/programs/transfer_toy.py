"""Toy with quarks: Z_3 gluon field on 2 spatial sites, one staggered quark (floating point; this does not verify the proofs).
(1) sum over all 6561 fields for two time steps, weight with det(D+m), against Tr (P H)^2;
(2) inequality (4.3) for an odd insertion (contraction 1+lam L, L antisymmetric, both signs of lam), N = 2, 4, 8, 16 steps; an even insertion as a comparison.
For Z_3 the factor det V_t is not 1 and enters the projection P as a character. Usage: python transfer_toy.py [seed]"""
import functools, itertools, sys
import numpy as np
np.seterr(all="ignore")
n, Ns = 3, 2; om = np.exp(2j * np.pi / n); LINKS = list(itertools.product(range(n), repeat=Ns)); ng = len(LINKS)
def Dsp(g):
    M = np.zeros((Ns, Ns), complex)
    for x in range(Ns): y = (x + 1) % Ns; M[x, y] += .5 * om ** g[x]; M[y, x] -= .5 * om ** (-g[x])
    return M
def det_full(gs, vs, m):
    Nt = len(gs); A = np.zeros((Nt * Ns, Nt * Ns), complex)
    for t in range(Nt):
        A[t*Ns:(t+1)*Ns, t*Ns:(t+1)*Ns] += m * np.eye(Ns) + (-1) ** t * Dsp(gs[t]); u = (t + 1) % Nt
        H = .5 * (-1 if t == Nt - 1 else 1) * np.diag([om ** v for v in vs[t]])
        A[t*Ns:(t+1)*Ns, u*Ns:(u+1)*Ns] += H; A[u*Ns:(u+1)*Ns, t*Ns:(t+1)*Ns] -= H.conj().T
    return np.linalg.det(A)
def build(beta, gam, m, rng):
    idx = {g: i for i, g in enumerate(LINKS)}; act = lambda v, g: idx[tuple((v[x] + g[x] - v[(x + 1) % Ns]) % n for x in range(Ns))]
    k1 = np.array([[np.exp(beta * np.cos(2 * np.pi * (a - b) / n)) for b in range(n)] for a in range(n)]); ev, O = np.linalg.eigh(k1); assert ev.min() > 0
    W = np.kron(k1, k1); r = O @ np.diag(np.sqrt(ev)) @ O.T; R = np.kron(r, r); phi = np.array([np.exp(gam * np.cos(2 * np.pi * sum(g) / n)) for g in LINKS])
    X = rng.normal(size=(ng, ng)); L = X - X.T; L /= np.linalg.norm(L, 2); E = X + X.T; E /= np.linalg.norm(E, 2)
    nm = 2 * Ns; nf = 2 ** nm; occ = [[j for j in range(nm) if s >> j & 1] for s in range(nf)]
    def Gam(A):
        G = np.zeros((nf, nf), complex)
        for a, p in enumerate(occ):
            for b, q in enumerate(occ):
                if len(p) == len(q): G[a, b] = np.linalg.det(A[np.ix_(p, q)]) if p else 1
        return G
    e = np.diag([1., -1.]).astype(complex); Z = np.zeros((2, 2)); QQ = np.zeros((ng * nf, ng * nf), complex); P = np.zeros_like(QQ)
    for i, g in enumerate(LINKS):     # transposed: later times stand to the right in this program
        q = np.block([[-2 * e @ (m * np.eye(2) + Dsp(g)), e], [e, Z]]); QQ[i*nf:(i+1)*nf, i*nf:(i+1)*nf] = phi[i] * Gam(q.conj())
    for v in LINKS:
        G = om ** sum(v) * Gam(np.diag([om ** (-a) for a in v] * 2)) / len(LINKS)
        for j, g in enumerate(LINKS): i = act(v, g); P[i*nf:(i+1)*nf, j*nf:(j+1)*nf] += G
    S = np.kron(R, np.eye(nf)); H = S @ QQ @ S
    return dict(W=W, R=R, phi=phi, L=L, E=E, P=P, H=H, nf=nf, act=act)
def growth(B, Y, lam, N):             # (1/N) log of |Tr (PH(1+lam Y))^N| / Tr (PH)^N; the trace can be negative for large lam
    A = B['P'] @ B['H']; C = A @ np.kron(np.eye(ng) + lam * Y, np.eye(B['nf'])); t = lambda M: np.trace(np.linalg.matrix_power(M / np.linalg.norm(A, 2), N)).real
    return np.log(abs(t(C)) / t(A)) / N
if __name__ == "__main__":
    rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); ok = True; over = 0
    for beta, gam, m in ((.5, .3, .1), (2., 1., .05), (4., -1., .5)):
        B = build(beta, gam, m, rng); W, R, phi = B['W'], B['R'], B['phi']; o = (R @ B['L'] @ R) / W; lam = .3; z0 = z1 = 0; mind = 9e9
        for a, g0 in enumerate(LINKS):
            for b, g1 in enumerate(LINKS):
                for v0 in LINKS:
                    for v1 in LINKS:
                        d = det_full([g0, g1], [v0, v1], m).real; mind = min(mind, d); i, j = B['act'](v0, g1), B['act'](v1, g0)
                        w = phi[a] * phi[b] * W[a, i] * W[b, j] * d; z0 += w; z1 += w * (1 + lam * o[a, i]) * (1 + lam * o[b, j])
        A = B['P'] @ B['H']; c = len(LINKS) ** 2 * .5 ** (2 * Ns); C = A @ np.kron(np.eye(ng) + lam * B['L'], np.eye(B['nf']))
        e1 = abs(np.trace(A @ A).real * c / z0 - 1); e2 = abs(np.trace(C @ C).real * c / z1 - 1); ev = np.linalg.eigvalsh(B['P'] @ B['H'] @ B['P'])
        q = [(l, N, growth(B, B['L'], l, N), .5 * np.log(1 + l * l)) for l in (.02, -.02, .1, -.1, .3, -.3, 1., -1.) for N in (2, 4, 8, 16)]
        over = max([over] + [growth(B, s * B['E'], l, N) / (.5 * np.log(1 + l * l)) for s in (1, -1) for l in (.02, .1) for N in (4, 16)])
        ok = ok and max(e1, e2) < 1e-9 and mind > 0 and all(x <= y + 1e-12 for _, _, x, y in q)
        print(f"beta={beta} spatial coupling={gam} m={m}: smallest det {mind:.2e}; sum over fields / trace - 1: {e1:.0e}, with insertion {e2:.0e}; lowest/highest eigenvalue of PHP {ev[0]/ev[-1]:.2f}; largest growth/bound for the odd insertion {max(x/y for _,_,x,y in q):.3f}")
    print(f"even insertion of the same norm: growth/bound up to {over:.1f} (values above 1 show that oddness is needed; this depends on the seed)")
    print("RESULT ok" if ok else "RESULT FAIL")
