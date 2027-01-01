# Random models of the class with a symmetry group G that turns the glue symmetry U = w K by a phase zeta: U u U^-1 = zeta u.
# Theorem 1: the lowest level of N = 2k electrons contains the character zeta^-k.   Theorem 2: 2E(N+1) >= E(N)+E(N+2), N even.
# Theorem 3: <(c*Mc)^2> <= |M|^2 (<N> + 2<D*D>) for odd M.   Controls leave the class and must fail.
import numpy as np, sys
from minors import G, d, pair_creator, peak
rng = np.random.default_rng(20270101); isy = np.array([[0, 1.], [-1, 0]]); sz = np.diag([1., -1])
def herm(n): A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)); return (A + A.conj().T) / 2 / np.sqrt(n)
class Model:
    """L cells on a ring with spin; w = phase_x * i s_y on cell x; quarter turn, third turn ... = shift of the cells."""
    def __init__(s, L, phases, boson, kind):
        s.L, s.n, s.w = L, 2 * L, np.kron(np.diag(phases), isy); s.u = np.kron(np.roll(np.eye(L), 1, axis=0), np.eye(2)); s.boson = boson
        z = s.w @ s.u.conj() @ np.linalg.inv(s.w) @ np.linalg.inv(s.u); s.zeta = z[0, 0]
        assert np.allclose(z, s.zeta * np.eye(s.n)) and np.allclose(s.w @ s.w.conj(), -np.eye(s.n))
        U = lambda A: s.w @ A.conj() @ np.linalg.inv(s.w); R = lambda A, k: np.linalg.matrix_power(s.u, k) @ A @ np.linalg.matrix_power(s.u.conj().T, k)
        s.even = lambda A: (A + U(A)) / 2; s.odd = lambda A: (A - U(A)) / 2; s.R = R
        any_ = (lambda A: A) if kind == 'not even' else s.even
        h = any_(herm(s.n)); s.h = sum(R(h, k) for k in range(L)) * rng.uniform(.3, 2)
        g1, g2 = rng.uniform(.1, 1.5, 2)
        if kind == 'odd attracts': g2 = -3 * g2
        s.vert = []                                   # list of (coefficient, matrix), orbits under G
        for _ in range(2):
            E, O = any_(herm(s.n)), s.odd(herm(s.n))
            s.vert += [(-g1, R(E, k)) for k in range(L)] + [(g2, R(O, k)) for k in range(L)]
        if kind == 'odd attracts': s.vert.append((-2., np.kron(np.eye(L), sz)))     # attraction through the spin: a ferromagnet, outside the class
        hb = any_(herm(s.n)) * 1.5
        if boson == 'none': s.Hb = np.zeros((1, 1)); s.Gb = np.eye(1); s.diag = []
        if boson == 'spins':                          # one two-level boson per cell, moved along by G, changes the hopping
            X, one = np.array([[0, 1], [1, 0.]]), np.eye(2)
            def at(A, x):
                M = np.eye(1)
                for y in range(L): M = np.kron(M, A if y == x else one)
                return M
            s.Hb = -rng.uniform(.3, 1.5) * sum(at(X, x) for x in range(L)) + rng.normal() * sum(at(sz, x) @ at(sz, (x + 1) % L) for x in range(L))
            Q = 2 ** L; s.Gb = np.zeros((Q, Q))
            for q in range(Q): b = [(q >> (L - 1 - x)) & 1 for x in range(L)]; s.Gb[sum(b[x] << (L - 1 - (x + 1) % L) for x in range(L)), q] = 1
            s.diag = [(np.diag(at(sz, x)), R(hb, x)) for x in range(L)]
        if boson == 'grid':                           # anharmonic oscillator x on a grid (off-diagonal entries <= 0), x -> -x under the turn
            x = np.linspace(-2, 2, 9); a = x[1] - x[0]
            s.Hb = (2 * np.eye(9) - np.eye(9, k=1) - np.eye(9, k=-1)) / (2 * a * a) + np.diag(-x ** 2 + .5 * x ** 4); s.Gb = np.eye(9)[::-1]
            s.diag = [(x, sum((-1) ** k * R(hb, k) for k in range(L)) / 2)]
        assert np.allclose(s.Gb @ s.Hb @ s.Gb.T, s.Hb) and (s.Hb - np.diag(np.diag(s.Hb))).max(initial=0) <= 0
    def H(s, N):
        F = d(s.h, N)
        for c, A in s.vert: B = d(A, N); F = F + c * (B @ B)
        return np.kron(s.Hb, np.eye(len(F))) + np.kron(np.eye(len(s.Hb)), F) + sum(np.kron(np.diag(x), d(A, N)) for x, A in s.diag)
def study(L, phases, boson, kind, runs, thermal):
    bad = tot = deg = 0; worst2 = 9.; most = 0; overlap = 9.; c3 = 0; nT = 0; wrong = 0
    for _ in range(runs):
        m = Model(L, phases, boson, kind); Hs = [m.H(N) for N in range(m.n + 1)]; ev = []
        nb = len(m.Hb); f = np.ones(nb) / np.sqrt(nb); R = np.ones((1, 1), complex)
        for N in range(m.n + 1):
            e, v = np.linalg.eigh(Hs[N]); ev.append(e)
            if N % 2 or N == 0: continue
            R = pair_creator(m.w, N - 2) @ R; R = R / np.linalg.norm(R); g = np.kron(m.Gb, G(m.u, N)); assert np.allclose(g @ Hs[N], Hs[N] @ g)
            chi = m.zeta ** (-(N // 2)); P = sum(chi ** (-k) * np.linalg.matrix_power(g, k) for k in range(L)) / L
            gap = np.linalg.eigvalsh(P @ Hs[N] @ P + 1e3 * (np.eye(len(e)) - P))[0] - e[0]; tot += 1; bad += gap > 1e-7
            k0 = (e < e[0] + 1e-7).sum(); deg += k0 > 1; overlap = min(overlap, np.linalg.norm(v[:, :k0].conj().T @ np.kron(f, R[:, 0])))
        E = [x[0] for x in ev]; worst2 = min([worst2] + [2 * E[N + 1] - E[N] - E[N + 2] for N in range(0, m.n - 1, 2)])
        if thermal:
            beta, mu = rng.choice([.3, 2., 20.]), rng.normal(); W = []
            for N in range(m.n + 1): e, v = np.linalg.eigh(Hs[N]); W.append((e - mu * N, v))
            e0 = min(x[0].min() for x in W); rho = [(v * np.exp(-beta * (e - e0))) @ v.conj().T for e, v in W]; Z = sum(np.trace(r).real for r in rho)
            mean = lambda op: sum(np.einsum('ij,ji->', rho[N], np.kron(np.eye(nb), op(N))).real for N in range(m.n + 1)) / Z
            def dd(N):
                if N < 2: return np.zeros((1 if N == 0 else m.n,) * 2)
                D = pair_creator(m.w, N - 2); return D @ D.conj().T
            bound = mean(lambda N: N * np.eye(len(Hs[N]) // nb)) + 2 * mean(dd)
            Ms = [m.odd(herm(m.n)) for _ in range(4)] + [np.kron(np.eye(L), sz)] + [A for c, A in m.vert if c > 0][:2]
            if kind == 'odd attracts': Ms = [A for c, A in m.vert if abs(c) > 0 and np.allclose(m.odd(A), A)]
            for M in Ms:
                r = mean(lambda N: d(M, N) @ d(M, N)) / np.linalg.norm(M, 2) ** 2 / bound; most = max(most, r); nT += 1; wrong += r > 1
            c3 = max(c3, mean(lambda N: N * N * np.eye(len(Hs[N]) // nb)) / bound)
    print('%-13s L=%d zeta^-1=%5.2f%+5.2fi boson=%-5s | T1: %3d of %3d levels violate, %d degenerate, smallest overlap %.1e | T2: min difference %8.4f' % (kind, L, (1 / m.zeta).real, (1 / m.zeta).imag, boson, bad, tot, deg, overlap, worst2)
          + (' | T3: %d ratios, max %.3f, above 1: %d; even M=1 reaches %.2f' % (nT, most, wrong, c3) if thermal else ''), flush=True)
    return bad, worst2, most, c3
if __name__ == '__main__':
    w3, w5 = np.exp(2j * np.pi / 3), np.exp(2j * np.pi / 5); ok = True
    for L, ph, b, runs, T in [(3, [1, w3, w3 ** 2], 'none', 40, 1), (3, [1, w3, w3 ** 2], 'spins', 20, 1), (4, [1, -1, 1, -1], 'none', 25, 1), (4, [1, -1, 1, -1], 'grid', 3, 0), (4, [1, 1j, -1, -1j], 'none', 25, 1), (3, [1, 1, 1], 'spins', 15, 1)]:
        r = study(L, ph, b, 'in class', runs, T); ok &= r[0] == 0 and r[1] > -1e-8 and r[2] <= 1
    c1 = study(3, [1, w3, w3 ** 2], 'none', 'not even', 30, 0); c2 = study(4, [1, -1, 1, -1], 'none', 'odd attracts', 20, 1)
    ok &= c1[0] > 0 and c1[1] < 0 and c2[0] > 0 and c2[2] > 1
    print('ALL AS EXPECTED (class obeys, controls fail)' if ok else 'NOT AS EXPECTED', '|', peak()); sys.exit(0 if ok else 1)
