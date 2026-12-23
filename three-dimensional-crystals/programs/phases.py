"""Floating point, no part of any proof: symmetric Fourier states (layers L, hexagonal cylinders H, body-centred cubic B, double gyroid G) and their energies by Newton steps in amplitudes and period."""
import numpy as np, itertools
def group(gens, dim):
    I = (tuple(map(tuple, np.eye(dim, dtype=int))), (0,) * dim); S = {I}; fr = [I]; G = [(tuple(map(tuple, np.array(R))), tuple(int(round(24 * x)) % 24 for x in w)) for R, w in gens]
    while fr:
        n = []
        for R, w in fr:
            for Q, u in G:
                M = np.array(Q) @ np.array(R); s = (np.array(Q) @ np.array(w) + np.array(u)) % 24; e = (tuple(map(tuple, M)), tuple(int(x) for x in s))
                if e not in S: S.add(e); n.append(e)
        fr = n
    return [(np.array(R), np.array(w) / 24.) for R, w in S]
E3 = np.eye(3, dtype=int); Z2 = [[-1, 0, 0], [0, -1, 0], [0, 0, 1]]; Y2 = [[-1, 0, 0], [0, 1, 0], [0, 0, -1]]; C3 = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]; D2 = [[0, 1, 0], [1, 0, 0], [0, 0, -1]]
G230 = [(E3, (.5, .5, .5)), (Z2, (.5, 0, .5)), (Y2, (0, .5, .5)), (C3, (0, 0, 0)), (D2, (.75, .25, .25)), (-E3, (0, 0, 0))]; G229 = [(E3, (.5, .5, .5))] + [(M, (0, 0, 0)) for M in (Z2, Y2, C3, D2, -E3)]
GHEX = [([[1, -1], [1, 0]], (0, 0)), ([[0, 1], [1, 0]], (0, 0))]; G1D = [([[-1]], (0,))]; HEXM = np.array([[1, .5], [.5, 1]])
class Phase:
    def __init__(s, gens, dim, metric, q2max, N):
        ops = group(gens, dim); m = int(np.ceil(np.sqrt(q2max / np.linalg.eigvalsh(metric)[0]))); seen = set(); L = []
        for h in itertools.product(range(-m, m + 1), repeat=dim):
            h = np.array(h); q2 = h @ metric @ h
            if q2 == 0 or q2 > q2max + 1e-9 or tuple(h) in seen: continue
            c = {}
            for R, w in ops: k = tuple(int(a) for a in h @ R); c[k] = c.get(k, 0) + np.exp(2j * np.pi * (h @ w))
            seen |= set(c)
            if max(abs(v) for v in c.values()) < 1e-9: continue
            U = np.zeros((N,) * dim, complex)
            for k, v in c.items(): U[tuple(np.array(k) % N)] += v / len(ops) * len(c)
            u = np.fft.ifftn(U) * N ** dim; u = u.imag if abs(u.real).max() < 1e-9 else u.real; L.append((q2, len(L), tuple(sorted(map(abs, h.tolist()))[::-1]), u.ravel() / np.sqrt(np.mean(u ** 2))))
        L.sort(key=lambda x: x[:2]); s.q = np.array([x[0] for x in L]); s.lab = [x[2] for x in L]; s.P = np.array([x[3] for x in L]); s.M = s.P.shape[1]; s.N, s.dim = N, dim
    def E(s, A, kap, t, g): u = A @ s.P; return .5 * np.sum((kap * (g * s.q - 1) ** 2 + t) * A * A) + np.mean(u * u * u * (-1 / 6 + u / 24))
    def solve(s, A, kap, t, g, it=60):
        A = A.copy(); n = len(A)
        for _ in range(it):
            u = A @ s.P; D = kap * (g * s.q - 1) ** 2 + t; r = np.append(D * A + s.P @ (u * u * (-.5 + u / 6)) / s.M, np.sum(kap * (g * s.q - 1) * s.q * A * A)); J = np.zeros((n + 1, n + 1))
            J[:n, :n] = np.diag(D) + (s.P * (-u + u * u / 2)) @ s.P.T / s.M; J[:n, n] = J[n, :n] = 2 * kap * (g * s.q - 1) * s.q * A; J[n, n] = np.sum(kap * s.q ** 2 * A * A); w, V = np.linalg.eigh(J); d = -V @ ((V.T @ r) / np.maximum(abs(w), 1e-6)); e0 = s.E(A, kap, t, g); st = 1.
            while st > 1e-8 and not s.E(A + st * d[:n], kap, t, g + st * d[n]) <= e0 + 1e-15: st /= 2
            A = A + st * d[:n]; g = g + st * d[n]
            if np.linalg.norm(r) < 1e-12: break
        return A, g, s.E(A, kap, t, g)
def make(name, level=1):
    return {'L': lambda: Phase(G1D, 1, np.eye(1), 25, 32), 'H': lambda: Phase(GHEX, 2, HEXM, 16, 24), 'B': lambda: Phase(G229, 3, np.eye(3), 20, 16), 'G': lambda: Phase(G230, 3, np.eye(3), 30 if level == 1 else 48, 24 if level == 1 else 32)}[name]()
def best(P, name, kap, t):     # lowest energy from a fixed list of starts; the uniform state has energy 0
    out = [(0., 1., np.zeros(len(P.q)))]; g0 = dict(L=(1.,), H=(1.,), B=(.5,), G=(.157, .162))[name]
    for a in (.8, 1.8, 2.8):
        for r in ((0,) if name != 'G' else (.36, -.36, .5, -.5)):
            for g in g0:
                A = np.zeros(len(P.q)); A[0] = a if r >= 0 else -a
                if name == 'G': A[1] = a * r
                A, g, e = P.solve(A, kap, t, g)
                if .05 < g < 3 and np.linalg.norm(A) > 1e-3: out.append((e, g, A))
    return min(out, key=lambda z: z[0])
