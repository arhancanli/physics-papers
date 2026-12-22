# Section 8: sites with three levels.  Signs in the basis of Proposition 8.1, and the phase inequality (Lemma 3.1) for two copies of one bond.
# usage: python3 three_levels.py [control]   control: sites outside the condition, where the inequality itself must fail
import sys, numpy as np
control = len(sys.argv) > 1; rng = np.random.default_rng(8); I = np.eye(3); k = lambda a, b: np.kron(I[a], I[b]); s2 = 2**-.5
def site(g1, g2, f):
    a = np.zeros((3, 3)); a[0, 1], a[1, 2] = g1**.5, g2**.5; A, B = np.kron(a, I), np.kron(I, a); F = np.kron(np.diag(f), I)+np.kron(I, np.diag(f)); return (A+B)*s2, (A-B)*s2/1j, F
nn = np.array([i+j for i in range(3) for j in range(3)]); vs = s2*(k(2, 0)+k(0, 2))
U = np.array([k(0, 0), s2*(k(1, 0)+k(0, 1)), 1j*s2*(k(1, 0)-k(0, 1)), s2*(k(1, 1)+vs), s2*(k(1, 1)-vs), 1j*s2*(k(2, 0)-k(0, 2)), s2*(k(2, 1)+k(1, 2)), 1j*s2*(k(2, 1)-k(1, 2)), k(2, 2)]).T
def signs(g1, g2, f):
    P, M, F = (U.conj().T@X@U for X in site(g1, g2, f)); off = F-np.diag(np.diag(F)); return max(abs(X.imag).max() for X in (P, M, F)) < 1e-12 and min(P.real.min(), M.real.min()) > -1e-12 and off.real.max() < 1e-12
def lowest_change(g1, g2, f, tries):
    P, M, F = site(g1, g2, f); one = np.eye(9); PP, MM = np.kron(P.conj().T, P), np.kron(M.conj().T, M); H0 = np.kron(F, one)+np.kron(one, F); N = np.add.outer(nn, nn).ravel(); m = 9.
    for n in range(2, 7):
        i = np.nonzero(N == n)[0]
        def e(ph): h = np.exp(1j*ph)*PP+np.exp(-1j*ph)*MM; return np.linalg.eigvalsh((H0-h-h.conj().T)[np.ix_(i, i)])[0]
        e0 = e(0.); m = min([m]+[e(ph)-e0 for ph in [np.pi/2]+list(rng.uniform(-np.pi, np.pi, tries))])
    return m
cases = [(1., x, (0., 0., F)) for x in ((.05, .2, 5., 20.) if control else (.5, .8, 1., 1.6, 2.)) for F in ((0.,) if control else (0., .5, 3.))]
if control: cases += [(1., 1., (0., 0., F)) for F in (-5., -8.)]
ok = True
for g1, g2, f in cases:
    s, m = signs(g1, g2, f), lowest_change(g1, g2, f, 20); print('gamma2/gamma1 = %.2f  f(0)+f(2)-2f(1) = %.1f  signs %s  smallest change of the energy %.3f' % (g2/g1, f[2], 'good' if s else 'bad', round(m, 3)+0.)); ok &= (m < -1e-4 and not s) if control else (m > -1e-9 and s)
if control: print('REFUSED signs and phase inequality fail outside the condition' if ok else 'RESULT a wrong case was not refused'); sys.exit(1 if ok else 0)
print('RESULT no violation of a claim' if ok else 'FAILED'); sys.exit(0 if ok else 1)
