"""Second program for arrays of rotors, written from the statements alone (floating point). Modes: ring (Theorem 2) | square (Theorem 1 on 3 x 3 islands, d = 2, with a static flux).
Ground state of the Hamiltonian with walls in normal coordinates, Gauss-Hermite points: H = p.Mp/2 + sum_b J_b (1 - cos phi_b) + walls, phi_b = q_b + v_j - v_i."""
import sys, resource, time
import numpy as np
from scipy.optimize import brentq
from scipy.sparse.linalg import LinearOperator, eigsh
BAD = []
def g(y):
    o = np.zeros_like(y); m = y > 0; z = 1-np.minimum(y[m], 1-1e-7); o[m] = 1/z**2-1-2*(1-z); return o
def ground(nv, bonds, q, J, M, n, delta, K, cap):          # cap: the walls are cut at cap*max J, far inside them, where the state is negligible
    A = np.zeros((len(bonds), nv))
    for b, (i, j) in enumerate(bonds): A[b, j] += 1; A[b, i] -= 1
    w, R = np.linalg.eigh(M); Mh = (R*np.sqrt(w))@R.T; ev, O = np.linalg.eigh(Mh@A.T@((J*np.cos(q))[:, None]*A)@Mh); assert abs(ev[0]) < 1e-9*ev[-1] < ev[1]
    om = np.sqrt(ev[1:]); D = nv-1; B = A@Mh@O[:, 1:]/np.sqrt(om)
    a = np.diag(np.sqrt(np.arange(1, n)), 1); x, T = np.linalg.eigh((a+a.T)/np.sqrt(2)); P2 = np.diag(np.arange(n)+.5)
    for k in range(n-2): P2[k, k+2] = P2[k+2, k] = -np.sqrt((k+1)*(k+2))/2
    T1 = T.T@P2@T/2; ax = np.meshgrid(*[x]*D, indexing='ij', sparse=True); dev = lambda b: sum(B[b, j]*ax[j] for j in range(D))
    V = np.zeros((n,)*D); wall = lambda p: (np.abs(p)-np.pi/2+2*delta)/delta
    for b in range(len(bonds)): p = q[b]+dev(b); V += J[b]*(1-np.cos(p)); V += K*g(wall(p))
    V = np.minimum(V, cap*J.max())
    def mv(f):
        r = V.ravel()*f.ravel()
        for j in range(D): r += om[j]*np.einsum('ab,ibk->iak', T1, f.reshape(n**j, n, -1), optimize=True).ravel()
        return r
    f0 = np.ones(1)
    for j in range(D): f0 = np.multiply.outer(f0, np.abs(T[0]))
    e, v = eigsh(LinearOperator((V.size,)*2, matvec=mv, dtype=float), k=1, which='SA', v0=f0.ravel(), tol=1e-11, ncv=8, maxiter=4000); P = (v[:, 0]**2).reshape(V.shape); r = []
    for b in range(len(bonds)):
        d = dev(b); m = (d*P).sum(); y = wall(q[b]+d); r.append((q[b]+m, ((d-m)**2*P).sum(), (np.sin(q[b]+d)*P).sum(), K*np.sqrt((g(np.where(y < 1, y, 0))**2*P).sum()), P[y > 0].sum()))
    return (e[0],)+tuple(np.array(r).T)
def par(Jm, Jp, qh, U, d, eta):                            # the constants of Theorem 2 and its two conditions
    s2 = 2/np.pi*np.sqrt(U/(Jm*np.sin(2*d))); K = max(Jp*d**3/6, 16*U/d**2); mb = qh+eta; X = (np.pi/2-2*d-mb)**2/4/s2; rho = Jp*s2/2+35*K/d*np.exp(-2*X)
    return X, s2, K, mb, rho, np.pi/2-4*d-mb >= np.sqrt(3*s2) and 2*rho < eta*Jm*np.cos(mb)
def best(Jm, Jp, qh, U):                                   # delta, eta with the largest exponent, None if the conditions hold for no pair
    A = np.pi/2-qh; r = [(par(Jm, Jp, qh, U, d, e)[0], d, e) for d in np.linspace(.01, .24, 70)*A for e in np.linspace(.02, .9, 60)*A if par(Jm, Jp, qh, U, d, e)[-1]]
    return max(r) if r else None
def ring():
    cases = [('weakest no. 4, U_x spread 1:5', [1.04, 1.02, 1.05, 1, 1.03], [1, .2, .6, .35, .8], 8), ('weakest no. 1, at the smallest U_x', [1, 1.06, 1.02, 1.04, 1.01], [.15, 1, .9, .5, .7], 8),
             ('two equal weakest, neighbours', [1, 1, 1.05, 1.03, 1.04], [1, .5, .8, .3, .9], 8), ('two equal weakest, apart', [1.2, 1, 1.5, 1.3, 1, 1.1], [1, .5, .8, .3, .9, .6], 7),
             ('J_b spread 1:3', [1, 3, 1.5, 2, 1.2, 2.5, 1.1, 1.7, 1.3], [1, .3, .5, .9, .2, .7, .4, .8, .6], 5), ('J_b spread 1:10, two weakest', [1, 10, 1, 1.3, 1.1, 4, 1.05, 1.2, 1.15], [1, .3, .5, .9, .2, .7, .4, .8, .6], 5)]
    for name, J, U, n in cases:
        J, U, L = np.array(J, float), np.array(U, float), len(J); I = brentq(lambda I: np.arcsin(np.minimum(1, I/J)).sum()-2*np.pi, 0, 1, xtol=1e-15); q = np.arcsin(I/J); lo, hi = 1e-12, .1
        for _ in range(30): mid = np.sqrt(lo*hi); lo, hi = (mid, hi) if best(1, J.max(), q.max(), mid) else (lo, mid)
        u = .8*lo; X, d, eta = best(1, J.max(), q.max(), u); X, s2, K, mb, rho, ok = par(1, J.max(), q.max(), u, d, eta)
        E, m, var, sn, wn, tail = ground(L, [(i, (i+1) % L) for i in range(L)], q, J, np.diag(u*U), n, d, K, 1e3); c = J*sn; lim = 2*rho/np.cos(mb)
        t = [ok, abs(c-I).max() <= 2*rho, abs(m-q).max() <= lim < eta, var.max() <= s2, tail.max() <= 2*np.exp(-2*X), wn.max() <= 3*K*np.exp(-X), np.ptp(c) < 1e-7*I]; ctl = abs(J*np.sin(2*np.pi/L)-I).max() > 2*rho
        if not (all(t) and ctl): BAD.append(name)
        print(f'L={L}, {name}: I/J_- = {I:.4f}, weakest junction at {np.degrees(q.max()):.1f} deg; all assumptions hold up to U/J_- = {lo:.1e} (E_J/E_C from {8/lo:.0e} on), run at {u:.1e}, delta {d:.3f}, eta {eta:.3f}, exponent {X:.1f};',
              f'|J<sin>-I| {abs(c-I).max():.1e} <= {2*rho:.1e}; spread of the currents {np.ptp(c):.0e}; |m-q| {abs(m-q).max():.1e} <= {lim:.1e}; var/sigma^2 {var.max()/s2:.2f}: {"ok" if all(t) else "FAIL"}; control, equal phases on all junctions, must be refused: {"ok" if ctl else "FAIL"}', flush=True)
def square():
    N = 3; idx = lambda a, b: a % N*N+b % N; bonds = [c for a in range(N) for b in range(N) for c in ((idx(a, b), idx(a+1, b)), (idx(a, b), idx(a, b+1)))]; k = 2*np.pi*np.arange(N)/N; e1 = (2-2*np.cos(k))[:, None]; e2 = e1.T; one = np.arange(18) % 2 == 0
    def run(name, Mk, U, q1, d, n, s2):
        M = np.array([[sum(Mk[i, j]*np.cos(k[i]*(a//N-b//N)+k[j]*(a % N-b % N)) for i in range(N) for j in range(N))/9 for b in range(9)] for a in range(9)]); u = max((e1*Mk).max(), (e2*Mk).max()); K = max(d**3/6, 4*u/d**2); X = (np.pi/2-2*d-q1)**2/4/s2; Z = (np.pi/2-4*d-q1)**2/2/s2
        q = np.where(one, q1, 0.); E, m, var, sn, wn, tail = ground(9, bonds, q, np.ones(18), M, n, d, K, 40.); up = 9*(1-np.cos(q1))+4.5*np.sqrt(2*u)+.33*36*K*np.exp(-Z); side = sn[~one].mean()
        print(f'3 x 3, {name}, U/J={U:g}, q={q1}, delta={d}: mean phase - q_b {abs(m-q).max():.0e}; var/sigma^2 {var.max()/s2:.2f}; mean sin {sn[one].min():.5f} >= {np.sin(q1)-s2/2:.5f}; energy {E:.4f} <= {up:.4f}; mean sin in direction 2 {side:+.1e}', end=' ')
        return [np.pi/2-4*d-q1 >= np.sqrt(3*s2), abs(m-q).max() < 1e-6, var.max() <= s2, sn[one].min() >= np.sin(q1)-s2/2, E <= up, tail.max() <= 2*np.exp(-2*X), wn.max() <= 3*K*np.exp(-X)], side
    for U, q1, d, n in ((1e-5, 1., .06, 4), (1e-4, .6, .05, 5)):
        r = np.sqrt(U/np.sin(2*d))
        for name, Mk, s2 in (('case G', np.full((N, N), U), 2/np.pi*r), ('case J, C_g = C/20', U/(.05+e1+e2), r/2)):
            t, side = run(name, Mk, U, q1, d, n, s2); ok = all(t) and abs(side) < 1e-9; print('ok' if ok else 'FAIL'); BAD.extend([] if ok else [name])
    s = []
    for c in (.45, -.45):                                  # a capacitance matrix without the reflection x_2 -> -x_2: the mean in direction 2 need not vanish
        Mk = 1e-3*(1+2*c*np.cos(k[:, None]-k[None, :])); s.append(run(f'no reflection symmetry, c={c}', Mk, 1e-3, .5, .1, 5, .5*np.sqrt(max((e1*Mk).max(), (e2*Mk).max())/np.sin(.2)))[1]); print()
    ok = s[0] < -1e-8 and s[1] > 1e-8; print('without the reflection symmetry the mean current in direction 2 is not 0:', 'ok' if ok else 'FAIL'); BAD.extend([] if ok else ['skew'])
mode = sys.argv[1]; {'ring': ring, 'square': square}[mode]()
print(f'{mode}: ' + ('ALL OK' if not BAD else 'FAILED '+str(BAD)) + f'; peak memory {resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3):.0f} MB, {time.process_time():.0f} s')
