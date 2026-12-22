"""Floating-point tests for Section 9; they illustrate the text and are not part of the proof.
1. The formula for T0 in Lemma 'base form' against the matrices, random fields.  2. The tail bound against the least value on 50 indices.
3. Eigenvalues s = sigma*Re of the scaled problem against the matrices of Section 5 (another parametrisation), and the limit alpha -> 0."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, scipy.linalg as sl
import long_generate as G, long2, generate
rng = np.random.default_rng(1); worst = 0.; nn = lambda x: np.vdot(x, x).real; Up, Dn, B, Rm = G.Up, G.Dn, G.B, G.Rm
for n in (1, 2, 5):
    for A in (0., .37, 1.):
        k, g, Q = 300., .2/n**2, 14; b = Q+12; M, K, V, T = G.ev(n, b, k, A, g); r2 = np.sqrt(2)*n; S = np.diag(np.ones(b-1), -1)
        Lp, Lm, Sp, Sm = -1j/r2*Up(n, b), 1j/r2*Dn(n-1, b), 1j/r2*Dn(n, b), -1j/r2*Up(n-1, b); y = np.zeros(b, complex); e = y.copy()
        y[:Q] = rng.normal(size=Q)+1j*rng.normal(size=Q); e[:Q] = rng.normal(size=Q)+1j*rng.normal(size=Q); hp, hm = y+Lp@e, -S@y+Lm@e; Lh = Sp@hp+Sm@hm; mu = e+A*Lh
        dp, dm = hp-Lp@mu, hm-Lm@mu; Bp, Bw, Bm = B(n+1, b), B(n, b), B(n-1, b); f = mu+A*(g*mu+Dn(n, b)@(Up(n, b)@mu)/n**2); Ld = Sp@dp+Sm@dm
        curl = n/2*(np.vdot(f, Ld)-np.vdot(Lp@f, dp)-np.vdot(Lm@f, dm)); rdr = (Rm(n, b).T@(Bp@dp)+Rm(n-1, b)@(Bm@dm))/np.sqrt(2); l2 = nn(Bp@dp)+nn(Bm@dm)
        t0 = nn(dp)+nn(dm)+A*l2+g*nn(mu)+A*g*(1+2/n**2)*nn(Bw@mu)+A*nn(Lh)+A*A*nn(Bw@Lh)-2/n*curl.real-2*k*g*np.vdot(Bw@mu, rdr).real+2*k*np.vdot(Bw@Ld, rdr).real
        v0 = l2+g*nn(Bw@mu)+A*nn(Bw@Lh); c = np.r_[y, e]; a = np.vdot(c, T@c).real, np.vdot(c, V@c).real; worst = max(worst, abs(a[0]-t0)/nn(c), abs(a[1]-v0)/nn(c))
print('formulas for V0 and T0, 9 pairs (n, alpha^2), random fields: agreement with the matrices to 1e-11 (relative):', worst < 1e-11)
rng = np.random.default_rng(3); low = 9.; bad = cnt = 0; L = 50
for n in (1, 2, 3, 7, 20):
    for q in (4, 7, 12, 25):
        for _ in range(60):
            k = 10**rng.uniform(0, 5); A = rng.choice([0, rng.uniform(0, 1), rng.uniform(0, 11)]); g = 10**rng.uniform(-3, .7)/n**2; t = long2.tail(n, q, k, A, g)
            if t <= 0: continue
            N = q+L; T = G.herm(G.ev(n, N, k, A, g)[3]); s = np.r_[q:N, N+q:2*N]; d = np.sqrt(np.r_[2*np.ones(L), g*np.ones(L)]); m = np.linalg.eigvalsh(T[np.ix_(s, s)]/np.outer(d, d))[0]; cnt += 1; bad += m < t; low = min(low, m/t)
    G.CC.clear()
print('tail bound: %d parameter sets with t > 0, violations %d, least ratio of true value and bound %.3f' % (cnt, bad, low)); diff = 0.
def lead(K, M): s = -sl.eigvals(K, M); return s[np.argmax(s.real)]
for n, k in ((1, 1000.), (1, 10000.), (2, 1000.)):
    for al in (1., .1, .01, .001, 0.):
        q = 60; M, K = G.ev(n, q, k, al*al, .1)[:2]; s = lead(K, M); line = f'n = {n}, alpha Re = {k:g}, alpha = {al:g}'+(f', Re = {k/al:g}' if al else ' (limit problem)')+f': s = {s.real:.6f} {s.imag:+.6f} i'
        if al: P = generate.fast('pipe', n, q+4); ix = np.concatenate([j*(q+4)+np.arange(q) for j in range(P[3])]); M, K = generate.ev(P, ix, al, k/al); s2 = lead(K, M); diff = max(diff, abs(s2-s))
        print(line)
print('largest difference to the matrices of Section 5 below 1e-5:', diff < 1e-5); ok = worst < 1e-11 and not bad and diff < 1e-5
print('RESULT long-wave tests:', 'as expected' if ok else 'NOT AS EXPECTED')
