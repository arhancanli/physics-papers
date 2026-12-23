"""Tests in small exact systems (floating point, not part of the proof): |Z(h)| <= Z(0); the infrared bound; the Gram property of nu/Q;
the formula for the colour correlation with a ghost vertex; the covariance of two bond energies."""
import itertools, sys
import numpy as np
from scipy.linalg import expm, sqrtm
rng = np.random.default_rng(5); good = True
def mats(q, w):
    Q = np.ones((q, q))+w*np.eye(q); P = np.zeros((q, q)); P[0, 0] = 1; H = np.real(sqrtm(Q)); Hi = np.linalg.inv(H); G = Hi@(P@Q-Q@P)@Hi
    Psi = (Q@P@np.linalg.inv(Q)@P@Q)/Q-np.outer(P.diagonal(), P.diagonal()); k1 = (w+q-1)/(w*(w+q))
    F = np.where(np.eye(q) > 0, k1/(1+w), k1); F[0, :] = F[:, 0] = k1*(1+w); F[0, 0] = (q-1)/(w*(w+q)); assert np.allclose(F, Psi)      # Lemma 3.2
    return Q, Psi, lambda u: H@expm(u*G)@H
def rings():
    top, room = 0, 9
    for q, w, z in itertools.product((2, 3, 5, 7), (.3, .9, 1.5, 4.), (0., .05, .5)):
        Q, Psi, W = mats(q, w); f = np.zeros(q); f[0] = 1; D = np.diag(np.exp(z*f)); T = D@Q
        for n in (4, 6):
            Z0 = np.trace(np.linalg.matrix_power(T, n))
            for _ in range(40):
                h = rng.normal(size=n)*rng.choice([.1, 1, 5]); M = np.eye(q)
                for i in range(n): M = M@D@W(h[i]-h[(i+1) % n])
                top = max(top, abs(np.trace(M))/Z0)
            pw = [np.linalg.matrix_power(T, m) for m in range(n+1)]; C = np.sum(D@(Q*Psi)*pw[n-1].T)/Z0; F = np.diag(f); g = [np.trace(F@pw[m]@F@pw[n-m])/Z0 for m in range(n)]
            for k in range(1, n): lam = 2-2*np.cos(2*np.pi*k/n); room = min(room, 1-lam*sum(g[m]*np.cos(2*np.pi*k*m/n) for m in range(n))/C)
    print('rings of 4 and 6 sites, q = 2, 3, 5, 7: largest |Z(h)|/Z(0) = %.6f, smallest 1 - S(k) lambda(k)/C = %.4f' % (top, room)); return top <= 1 and room >= -1e-12
def torus(X, Y, q, w, z, tests):
    Q, Psi, W = mats(q, w); st = np.array(list(itertools.product(range(q), repeat=X))); N = len(st); f = (st == 0).astype(float); site = np.exp(z*f.sum(1))
    def Zh(h):
        M = None
        for y in range(Y):
            r = site.copy(); U = np.ones((N, N))
            for x in range(X): r *= W(h[y][x]-h[y][(x+1) % X])[st[:, x], st[:, (x+1) % X]]; U = U*W(h[y][x]-h[(y+1) % Y][x])[np.ix_(st[:, x], st[:, x])]
            M = r[:, None]*U if M is None else M@(r[:, None]*U)
        return np.trace(M)
    Z0 = Zh(np.zeros((Y, X))); top = max(abs(Zh(rng.normal(size=(Y, X))*s))/Z0 for s in [.05, .3, 1, 3]*tests)
    r = site.copy(); U = np.ones((N, N))
    for x in range(X): r *= Q[st[:, x], st[:, (x+1) % X]]; U = U*Q[np.ix_(st[:, x], st[:, x])]
    T = r[:, None]*U; pw = [np.eye(N)]
    for i in range(Y): pw.append(pw[-1]@T)
    G = np.array([[np.sum(f[:, 0][:, None]*pw[y]*f[:, x][None, :]*pw[Y-y].T)/Z0 for x in range(X)] for y in range(Y)])
    mg = pw[Y].diagonal()/Z0; Ch = np.sum(mg*Psi[st[:, 0], st[:, 1]]); Cv = np.sum(T*pw[Y-1].T/Z0*Psi[np.ix_(st[:, 0], st[:, 0])])
    nu = np.zeros((q, q)); np.add.at(nu, (st[:, 0], st[:, 1]), mg); ev = np.linalg.eigvalsh(nu/Q).min(); room = 9
    for ky, kx in itertools.product(range(Y), range(X)):
        if kx or ky:
            S = sum(G[y][x]*np.cos(2*np.pi*(kx*x/X+ky*y/Y)) for x in range(X) for y in range(Y)); a, b = 2-2*np.cos(2*np.pi*kx/X), 2-2*np.cos(2*np.pi*ky/Y); room = min(room, 1-S*(a+b)**2/(a*Ch+b*Cv))
    print('torus %d x %d, q = %d, w = %.2f, zeta = %.2f: largest |Z(h)|/Z(0) = %.6f, smallest room in the infrared bound %.4f, smallest eigenvalue of nu/Q %.1e' % (X, Y, q, w, z, top, room, ev)); return top <= 1 and room >= 0 and ev >= 0
def ghost(q, w, z):       # 2 x 2 square plus one site; edges to a ghost: compares (6.1) with direct summation over colours, and the covariance of bond energies
    n, E = 5, [(0, 1), (1, 3), (3, 2), (2, 0), (3, 4)]; v = np.exp(z)-1; Zs = 0; f0 = 0; f0x = np.zeros(n); en = np.zeros(len(E)); ee = np.zeros((len(E), len(E)))
    for s in itertools.product(range(q), repeat=n):
        W = np.exp(z*s.count(0))*(1+w)**sum(s[a] == s[b] for a, b in E); Zs += W; f0 += W*(s[0] == 0); f0x += [W*(s[0] == 0 == s[x]) for x in range(n)]; e = np.array([s[a] == s[b] for a, b in E], float); en += W*e; ee += W*np.outer(e, e)
    f0 /= Zs; f0x /= Zs; en /= Zs; cov = ee/Zs-np.outer(en, en); Zc = 0; both = np.zeros(n); u = np.zeros(n); d = np.zeros(n); AE = E+[(x, n) for x in range(n)]
    for m in range(1 << len(AE)):
        p = list(range(n+1))
        def fd(i):
            while p[i] != i: i = p[i]
            return i
        W = 1.
        for b, (i, j) in enumerate(AE):
            if m >> b & 1: W *= w if b < len(E) else v; p[fd(i)] = fd(j)
        r = [fd(i) for i in range(n+1)]; W *= q**(len(set(r))-1); Zc += W; g = r[n]
        for x in range(n): both[x] += W*(r[0] == g == r[x]); u[x] += W*(r[x] == g); d[x] += W*(r[0] == r[x] != g)
    both /= Zc; u /= Zc; d /= Zc; th = 1/q+(1-1/q)*u; rhs = th[0]*th+(1-1/q)**2*(both-u[0]*u)+(1-1/q)/q*d; err = abs(rhs-f0x).max()+abs(Zc/Zs-1)+abs(th[0]-f0)
    print('ghost vertex, q = %d, w = %.2f, zeta = %.2f: largest error of (6.1) %.1e, smallest covariance of bond energies %.4f, smallest P(both)-u u\' %.4f' % (q, w, z, err, cov.min(), (both-u[0]*u).min())); return err < 1e-10 and cov.min() >= 0 and (both-u[0]*u).min() >= 0
good &= rings(); good &= torus(4, 4, 2, .56, .02, 10); good &= torus(4, 4, 3, .75, .02, 6); good &= torus(4, 6, 3, 1.2, .3, 4); good &= torus(4, 4, 5, 1.1, .02, 2)
good &= ghost(3, .8, .1); good &= ghost(4, 1.3, .5); print('SMALL TESTS:', 'PASSED' if good else 'FAILED'); sys.exit(0 if good else 1)
