"""Set one, program 4. Lemma 2.4: the lower bound rho_* >= 3 lam/U, where lam = lam_2(U) in (0,1) is the root of
f(l) = (U/64) [1/l - 3/(1-l) - 3/(2-l) - 1/(3-l)] = 1.  f decreases on (0,1), so f(l) > 1 proves lam > l.
Part 1 uses exact fractions and proves the numbers of Table 2.  Control: the same test must refuse a value above the root.
Part 2 (floating point, no part of a proof): a larger lower bound of rho_* from trial states, see Section 14."""
import resource, sys, time
from fractions import Fraction as F
import numpy as np
t0 = time.time()
f = lambda l, U: U/64*(1/l-3/(1-l)-3/(2-l)-1/(3-l))
ok = True; bound = {}
for U, r in ((F(1), F(435, 10**4)), (F(5), F(335, 10**4)), (F(10), F(258, 10**4)), (F(43, 2), F(167, 10**4))):
    l = r*U/3; good = 0 < l < 1 and f(l, U) > 1; bad = f(l+F(1, 100), U) > 1; ok &= good and not bad; bound[float(U)] = float(r)
    print(f'U = {U}: rho_* >= {float(r)} proved: {good}; control: a value of lam_2 larger by 0.01 is accepted: {bad}')


def lam(m, U, n=8):                                                    # lowest energy of m bosons on the cube with 8 sites
    if m < 2:
        return 0.
    st = []

    def rec(p, k, r):
        if k == n-1:
            st.append(tuple(p+[r])); return
        for q in range(r+1):
            rec(p+[q], k+1, r-q)
    rec([], 0, m); ix = {s: i for i, s in enumerate(st)}; H = np.zeros((len(st),)*2)
    for i, s in enumerate(st):
        H[i, i] = .75*m+U/16*sum(q*(q-1) for q in s)
        for x in range(8):
            for k in range(3):
                y = x ^ (1 << k)
                if s[x]:
                    t = list(s); t[x] -= 1; t[y] += 1; H[ix[tuple(t)], i] -= .25*np.sqrt(s[x]*(s[y]+1.))
    return np.linalg.eigvalsh(H)[0]


rs = np.linspace(.002, 1.5, 750); low = 9
for U in (1., 5., 10., 21.5):
    L = np.array([lam(m, U) for m in range(6)]); lo = lambda r: -6*r+np.interp(8*r, np.arange(6), L)
    assert L[4] >= 3*L[2]-1e-12 and 3*L[2]/U >= bound[U]
    q = 7; a = np.diag(np.sqrt(np.arange(1., q)), 1); N = np.diag(np.arange(q)*1.); pts = [(0., 0.)]
    for mu in np.linspace(-5.99, min(1.2*U, 8), 500):                  # product states, found self-consistently
        g = .5
        for _ in range(400):
            p = np.linalg.eigh(U/2*(N@N-N)-mu*N-6*g*(a+a.T))[1][:, 0]; g0, g = g, abs(p@a@p)
            if abs(g-g0) < 1e-13:
                break
        pts.append((p@N@p, -6*g*g+U/2*(p@(N@N-N)@p)))
    pts = np.array(sorted(pts)); up = lambda r: np.interp(r, pts[:, 0], pts[:, 1]); r2 = rs[rs < .49]
    mus = max(((lo(.5)-up(r2))/(.5-r2)).max(), 2*lo(.5)); best = 0
    for r in rs[rs < .5]:
        rp = rs[(rs > r+.004) & (rs < min(1.4, pts[-1, 0]))]
        if ((up(rp)-lo(r))/(rp-r)).min() < mus:
            best = r
    low = min(low, best); print(f'floating point, U = {U}: mu_* >= {mus:.3f}, rho_* >= {best:.3f}', flush=True)
print('VALUE smallest', f'{low:.4f}')
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
