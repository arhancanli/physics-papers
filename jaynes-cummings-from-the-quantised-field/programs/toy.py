"""First program. Atom with 7 levels (p^2 + x^2/4 + q x^4, q = 0.15) and three field modes, coupling p.A + A^2, no rotating-wave approximation.
usage: toy.py atom | oscillator   (oscillator: q = 0, equidistant levels: the control)"""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss; guard()
import numpy as np
C = np.array([0.30, 0.25, 0.35]); L = 7
def atom(q):
    n = 80; a = np.diag(np.sqrt(np.arange(1, n)), 1); x = a + a.T; p = (a - a.T)/2; e, u = np.linalg.eigh(-(p@p) + x@x/4 + q*np.linalg.matrix_power(x, 4))
    return e[:L] - e[0], (u.T@p@u)[:L, :L]                    # momentum = -i K with K real and antisymmetric
def system(E, K, g, wc, nc, no=2):
    """matrix of H on atom x mode c x two further modes; field = i(a^* - a), so that everything is real"""
    d = (L, nc, no, no); w = (wc, 0.62*E[1], 1.71*E[1])
    def op(m, k):
        r = np.eye(1)
        for j, s in enumerate(d): r = np.kron(r, m if j == k else np.eye(s))
        return r
    H = op(np.diag(E), 0); F = 0
    for l in range(3):
        b = np.diag(np.sqrt(np.arange(1, d[l+1])), 1); H = H + w[l]*op(b.T@b, l+1); F = F + C[l]*op(b.T - b, l+1)
    return H + 2*g*F@op(K, 0) - g*g*F@F, nc*no*no, no*no           # H, size of an atomic block, step from n to n+1
def shift(E, K, wc):
    """s = S_g - S_e from the second-order formula of the paper"""
    w = (wc, 0.62*E[1], 1.71*E[1]); m = lambda l, j, k: (2*C[l]*K[j, k])**2; r = 2*C[0]**2
    for l in range(3):
        for j in range(L):
            r -= m(l, j, 0)/(E[j] + w[l])*(2 if l == 0 else 1)
            if not (l == 0 and j == 0): r += m(l, j, 1)/(E[j] - E[1] + w[l])
    return r - sum(m(0, j, 0)/(E[j] - wc) for j in range(L) if j != 1)
if __name__ == '__main__':
    kind = sys.argv[1]; E, K = atom(0.15 if kind == 'atom' else 0.0); w0 = E[1]; v = 2*C[0]*abs(K[0, 1]); rng = np.random.default_rng(1); val = lambda n, x: print('VALUE %s_%s %.8g' % (kind, n, x))
    val('E2_over_w0', E[2]/w0); val('v', v)
    if kind == 'atom':
        for g in (0.08, 0.04, 0.02, 0.01):                       # one excitation, mode on resonance, very long times
            H, B, st = system(E, K, g, w0, 5, 3); ev, U = np.linalg.eigh(H); c = U[B]; k = np.argsort(-c*c)[:2]; om = abs(ev[k[0]] - ev[k[1]])
            f = lambda t: np.sum(abs((U[B:2*B]*c)@np.exp(-1j*np.outer(ev, t)))**2, axis=0)
            t = np.concatenate([rng.uniform(0, 50/g, 1500), rng.uniform(0, 1e7/g, 1500)]); val('exact_splitting_g%.2f' % g, abs(f(t) - np.cos(om*t/2)**2).max()/g**2)
            t = np.pi/abs(om - 2*g*v) + np.linspace(0, 4/(g*v), 400); val('gv_formula_late_g%.2f' % g, abs(f(t) - np.cos(g*v*t)**2).max()); val('late_time_times_g3_g%.2f' % g, t[0]*g**3)
            val('splitting_error_over_g3_g%.2f' % g, (om - 2*g*v)/g**3); rss(200)
        for g in (0.04, 0.02, 0.01):                              # mode frequency at which the two dressed states contain the excited atom with equal weight
            def bal(x):
                H, B, st = system(E, K, g, w0 + x, 4, 3); ev, U = np.linalg.eigh(H); k = np.sort(np.argsort(-U[B]**2)[:2]); return U[B, k[1]]**2 - U[B, k[0]]**2
            x = np.array([-2, -1, 0, 1, 2])*g*g; p = np.polyfit(x/g**2, [bal(z) for z in x], 1); val('balance_found_g%.2f' % g, -p[1]/p[0]); val('balance_formula_g%.2f' % g, -shift(E, K, w0)); val('balance_without_shift_g%.2f' % g, 0.0)
    for g in (0.01, 0.005, 0.0025):                              # Fock states |excited, n-1>: state error against Jaynes-Cummings
        H, B, st = system(E, K, g, w0, 34); ev, U = np.linalg.eigh(H); worst = 0; inv = 0
        for n in (1, 4, 16, 25):
            i, j = B + (n-1)*st, n*st; W = g*v*np.sqrt(n)
            for t in (0.5/W, 5/W, 50/W):
                y = U@(np.exp(-1j*(ev - n*w0)*t)*U[i]); q = np.zeros(len(ev), complex); q[i] = np.cos(W*t); q[j] = -1j*np.sin(W*t)*np.sign(H[j, i]); e = np.linalg.norm(y - q); worst = max(worst, e/(g*np.sqrt(n) + g*g*n*t))
                if n > 1 and t < 10/W: inv = max(inv, e)
        val('fock_ratio_g%.4f' % g, worst); val('fock_error_few_periods_g%.4f' % g, inv); rss(200)
    print('memory %.0f MB' % rss(200)); print('RESULT done')
