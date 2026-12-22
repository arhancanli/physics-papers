"""Exact diagonalisation of small rings and of the 3 x 3 torus at T > 0: tests the inequalities of the paper that hold in every volume.

usage: python3 small_systems.py [control] [i/n]        i/n: only part i of n of the cases
Not part of the proof.  Floating point.  The particle number is cut off; cases whose truncated weight is above 2e-3 are not used,
and a relative excess of 5e-4 is attributed to the cut-off.  In these tests 2d is the number of neighbours of a site.
"""
import itertools, sys
import numpy as np
h = lambda t: t * np.log1p(1 / t)
s_ = lambda t: h(t) + np.log1p(t)
RNG = np.random.default_rng(7)


def run(Ls, Nmax, U, T, m):
    d = len(Ls); sites = list(itertools.product(*[range(l) for l in Ls])); V = len(sites); ix = {x: i for i, x in enumerate(sites)}
    adj = np.zeros((V, V))
    for x in sites:
        for j in range(d):
            y = list(x); y[j] = (y[j] + 1) % Ls[j]; adj[ix[x], ix[tuple(y)]] += 1; adj[ix[tuple(y)], ix[x]] += 1
    qs = [np.array([2 * np.pi * k / l for k, l in zip(kk, Ls)]) for kk in sites]; eps = np.array([2 * np.sum(1 - np.cos(q)) for q in qs])
    wave = np.array([[np.exp(-1j * np.dot(q, x)) for x in sites] for q in qs]) / np.sqrt(V); beta = 1 / T; mu = m - 2 * d
    basis, pos = [], []
    for N in range(Nmax + 2):
        b = []

        def rec(i, left, cur):
            if i == V - 1:
                b.append(tuple(cur + [left])); return
            for n in range(left + 1):
                rec(i + 1, left - n, cur + [n])
        rec(0, N, []); basis.append(b); pos.append({x: i for i, x in enumerate(b)})
    ann = [None]                                                      # ann[N][x] maps N particles to N-1
    for N in range(1, Nmax + 2):
        M = np.zeros((V, len(basis[N - 1]), len(basis[N])))
        for j, b in enumerate(basis[N]):
            for x in range(V):
                if b[x]:
                    c = list(b); c[x] -= 1; M[x, pos[N - 1][tuple(c)], j] = np.sqrt(b[x])
        ann.append(M)
    ev, vec, inter = [], [], []
    for N in range(Nmax + 2):
        I = np.array([U / 2 * sum(n * (n - 1) for n in b) for b in basis[N]], float); Hm = np.diag(I - mu * N)
        for x in range(V):
            for y in range(V):
                if N and adj[x, y]:
                    Hm -= adj[x, y] * ann[N][x].T @ ann[N][y]
        e, v = np.linalg.eigh(Hm); ev.append(e); vec.append(v); inter.append(I)
    Z = sum(np.exp(-beta * e).sum() for e in ev[:Nmax + 1]); p = [np.exp(-beta * e) / Z for e in ev]; tail = p[Nmax].sum()
    gam, ym, yp = np.zeros(V), np.zeros(V), np.zeros(V); x, w = np.polynomial.legendre.leggauss(48); tau = beta * (x + 1) / 2; wt = beta * w / 2
    gm, gp = np.zeros((V, 48)), np.zeros((V, 48))
    for N in range(1, Nmax + 2):
        dE = ev[N - 1][:, None] - ev[N][None, :]
        for k in range(V):
            W = abs(vec[N - 1].T @ np.tensordot(wave[k], ann[N], 1) @ vec[N]) ** 2
            if N <= Nmax:
                gam[k] += np.sum(W @ p[N]); ym[k] += np.sum(W * dE * p[N][None, :]); gm[k] += np.array([np.sum(W * np.exp(-t * dE) * p[N][None, :]) for t in tau])
            if N - 1 <= Nmax:
                yp[k] += np.sum(W * (-dE) * p[N - 1][:, None]); gp[k] += np.array([np.sum(W * np.exp(t * dE) * p[N - 1][:, None]) for t in tau])
        ann[N] = None
    N_ = gam.sum(); rho = N_ / V; I = sum(np.sum((vec[N] ** 2 * inter[N][:, None]) @ p[N]) for N in range(Nmax + 1)); g0 = gam[0]
    G = np.sum(gam * np.cos([q[0] for q in qs])) / V; Mp = yp + ym; true, wrong = {}, {}

    def put(D, name, l, r):
        D[name] = max(D.get(name, -9), l / r if r > 0 else (0 if l <= 0 else 9))
    idx = lambda kk: ix[tuple(k % l for k, l in zip(kk, Ls))]
    x0 = 2 * U * rho ** 2 - U * max(rho * (rho - 1), 0); xx = max(x0 - g0 / V * Mp[0], 0); th = max(G - g0 / V, 0)
    put(true, '(4.2) M_p = eps_p + 2 U rho - 2d - mu', np.max(abs(Mp - (eps + 2 * U * rho - m))) + 1, 1 + 20 * tail * Nmax)
    put(true, '(4.20) chemical potential', g0 / V * Mp[0], x0 + 2 * T / V + G * min(e for e in eps if e > 1e-9))
    for k in range(V):
        put(true, '(4.3) lower bound of Y_-', -ym[k], T * h(gam[k])); put(true, '(4.3) lower bound of Y_+', T * (1 + gam[k]) * np.log1p(1 / gam[k]), yp[k])
        if k == 0:
            continue
        chi = np.array([np.sum(wt * gp[idx(np.add(sites[r], sites[k]))] * gm[r]) for r in range(V)]); D = np.array([eps[idx(np.add(sites[r], sites[k]))] - eps[r] for r in range(V)])
        put(true, '(3.10) all momenta', np.sum(D ** 2 * chi), 2 * eps[k] * G * V); put(wrong, '(3.10), right side lowered by 10%', np.sum(D ** 2 * chi), 1.8 * eps[k] * G * V)
        cap = 1 + (th * xx / (g0 / V * (eps[k] * th + xx)) if xx > 0 else 0) + 2 * T / (eps[k] * g0)
        put(true, '(4.19) response of the condensate', eps[k] * chi[0] / g0, cap)
        c = g0 * Mp[k] + gam[k] * Mp[0] + Mp[0] + Mp[k]; X = cap * g0 / eps[k]
        put(true, 'Section 5: Falk-Bruch with (4.19)', g0 * (2 * gam[k] + 1) + gam[k], np.sqrt(X * c) / np.tanh(beta / 2 * np.sqrt(c / X)))
    left = np.sum(eps * gam) + I - T * np.sum(s_(gam)); best = -9; worst2 = -9    # (6.1) with trial occupations b
    for t in range(40):
        b = 1 / np.expm1((eps[1:] + RNG.uniform(0, 3)) / (T * RNG.uniform(.2, 1.2))); r = b.sum() / V
        if r <= rho:
            base = np.sum(eps[1:] * b - T * s_(b)) + U * V / 2 * 2 * rho ** 2; cond = U * V / 2 * (rho - r) ** 2
            best = max(best, left - base + cond); worst2 = max(worst2, left - base + 2 * cond)
    put(true, '(6.1) free energy of the trial state (difference + 1)', best + 1, 1); put(wrong, '(6.1) with a doubled condensate term (difference + 1)', worst2 + 1, 1)
    lam, vv = np.linalg.eigh(adj); heat = lambda t: (vv * np.exp(t * (lam - 2 * d))) @ vv.T; K = [None] + [heat(n * beta) for n in range(1, 401)]
    q = np.array([0] + [K[n][0, 0] for n in range(1, 401)]); one = np.real(wave.conj().T @ np.diag(gam) @ wave)
    if m < 0:
        dom = sum(np.exp(n * beta * m) * K[n] for n in range(1, 401)); put(true, '(9.4) comparison with free paths', np.max(one / dom), 1); put(wrong, '(9.4), right side lowered by 10%', np.max(one / dom), .9)
    f = np.exp(2 * beta * m) * (1 - (1 - np.exp(-U * beta)) * q[1])
    if f < 1:
        put(true, '(9.5) two legs', g0, (np.exp(beta * m) + f) / (1 - f))
    S = [0, 0] + [beta * n / 2 * sum(q[k] * q[n - k] for k in range(1, n)) / q[n] for n in range(2, 60)]
    put(true, '(9.6) lower bound of the density', sum(q[n] * np.exp(n * beta * (m - U * rho) - U * S[n]) for n in range(1, 60)), rho)
    put(wrong, '(9.6) without the self-interaction S_n', sum(q[n] * np.exp(n * beta * (m - U * rho)) for n in range(1, 60)), rho)
    return tail, rho, true, wrong


if __name__ == '__main__':
    cases = [((4,), 9, 1., 2., -.5), ((4,), 9, 1., 1., .8), ((4,), 9, 3., 1.5, 1.5), ((4,), 9, .3, 1., -.3), ((4,), 9, 8., 2., 3.), ((3,), 12, 1., 2., .5),
             ((3,), 12, .2, 1., -.2), ((5,), 7, 2., 1., .6), ((5,), 7, 5., .5, 2.), ((3, 3), 4, 1., 1., -2.2), ((3, 3), 4, 4., 1., -2.), ((3, 3), 4, .2, .7, -1.6)]
    for x in sys.argv[1:]:
        if '/' in x:
            i, n = map(int, x.split('/')); cases = cases[i - 1::n]
    control = 'control' in sys.argv; T, Wr, used = {}, {}, 0
    for c in cases:
        tail, rho, a, b = run(*c); print('sizes %s, U=%g, T=%g, mu+2d=%g: density %.3f, %s' % ('x'.join(map(str, c[0])), c[2], c[3], c[4], rho, 'used' if tail < 1.8e-3 else 'truncated weight too large, not used'))
        if tail < 1.8e-3:
            used += 1
            for D, E_ in ((T, a), (Wr, b)):
                for k, v in E_.items():
                    D.setdefault(k, []).append(v)
    D = Wr if control else T
    for k, v in D.items():
        print('%-58s largest left/right %.3f in %d cases  %s' % (k, max(v), len(v), 'violated' if max(v) > 1.0005 else 'not violated'))
    if control:
        ok = all(max(v) > 1.0005 for v in Wr.values()); print('REFUSED: every changed inequality is violated' if ok else 'ACCEPTED a changed inequality'); sys.exit(1 if ok else 0)
    ok = all(max(v) < 1.0005 for v in T.values()); print('RESULT %s' % ('no violation in %d cases' % used if ok else 'VIOLATED')); sys.exit(0 if ok else 1)
