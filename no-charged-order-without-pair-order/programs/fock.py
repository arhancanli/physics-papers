# Program 1: exact diagonalisation on the whole Fock space (3 or 4 sites, electrons with their signs, any temperature).
# usage: fock.py test SEED      random systems that satisfy the hypotheses: every inequality of the paper must hold
#        fock.py control none | field | repulsion | flux       one hypothesis dropped at a time: the inequality must FAIL (none: must hold)
import sys, math, itertools
import numpy as np
TOL = 1e-9
def fermions(m):
    a = np.array([[0., 1.], [0., 0.]]); z = np.diag([1., -1.]); one = np.eye(2); out = []
    for j in range(m):
        M = np.eye(1)
        for k in range(m): M = np.kron(M, z if k < j else (a if k == j else one))
        out.append(M)
    return out
class System:
    """H = sum A_xy c*_xu c_yu + B_xy c*_xd c_yd - sum U_x n_xu n_xd - sum J_xy b*_x b_y - sum_{x<y} W_xy n_x n_y; thermal state, second operator at imaginary time tau"""
    def __init__(s, A, B, U, J=None, W=None, beta=1., tau=0.):
        n = s.n = len(U); f = fermions(2*n); s.u, s.d = f[:n], f[n:]; s.b = [s.d[x] @ s.u[x] for x in range(n)]; s.one = np.eye(4**n)
        num = [s.u[x].T @ s.u[x] + s.d[x].T @ s.d[x] for x in range(n)]; H = np.zeros((4**n, 4**n), complex)
        for x in range(n):
            H -= U[x]*s.b[x].T @ s.b[x]
            for y in range(n):
                H += A[x, y]*s.u[x].T @ s.u[y] + B[x, y]*s.d[x].T @ s.d[y]
                if J is not None and x != y: H -= J[x, y]*s.b[x].T @ s.b[y]
                if W is not None and x < y: H -= W[x, y]*num[x] @ num[y]
        e, v = np.linalg.eigh(H); e = e-e[0]; s.Z = np.exp(-beta*e).sum()
        s.E1 = (v*np.exp(-(beta-tau)*e)) @ v.conj().T; s.E2 = (v*np.exp(-tau*e)) @ v.conj().T
        s.dens = [np.trace(s.E1 @ s.E2 @ sum(f[x].T @ f[x] for x in range(n))).real/s.Z/n for f in (s.u, s.d)]
        s.G = np.array([[s.cor(s.b[y].T, s.b[x]) for x in range(n)] for y in range(n)])          # <b*_y ; b_x>
        s.Gc = np.array([[s.cor(s.b[y], s.b[x].T) for x in range(n)] for y in range(n)])         # <b_y ; b*_x>
        F1, F2 = s.E1 @ s.E2, s.one; s.G0 = np.array([[np.trace(F1 @ s.b[y].T @ s.b[x])/s.Z for x in range(n)] for y in range(n)])   # equal times
    def cor(s, Y, X): return np.trace(s.E1 @ Y @ s.E2 @ X)/s.Z
    def mono(s, Wu, Xu, Wd, Xd):
        M = s.one
        for f, W, X in ((s.u, Wu, Xu), (s.d, Wd, Xd)):
            for x in W: M = M @ f[x].T
            for x in X: M = M @ f[x]
        return M
def per(M): return sum(math.prod(M[i, p[i]] for i in range(len(M))) for p in itertools.permutations(range(len(M)))) if len(M) else 1.
def pure(s, Yu, Yd, Xu, Xd):
    """|<O*_Y;O_X>| divided by the bound of Theorem 2 with permanents"""
    l = abs(s.cor(s.mono((), Yu, (), Yd).T, s.mono((), Xu, (), Xd))); r = 1.
    for Y, X in ((Yu, Xu), (Yd, Xd)): p = len(X); r *= p**p/math.factorial(p)*per(abs(s.G[np.ix_(Y, X)]))
    return l, math.sqrt(max(r, 0.))
def general(s, sets):
    """|<O*_2;O_1>|, the bound of Theorem 3 and the sharper one of its proof; sets = (W1,X1,W2,X2) for up, then for down"""
    (W1, X1, W2, X2), (w1, x1, w2, x2) = sets
    l = abs(s.cor(s.mono(W2, X2, w2, x2).T, s.mono(W1, X1, w1, x1))); r = r2 = 1.
    for (a, b, c, d) in sets:                       # a = W1, b = X1, c = W2, d = X2
        eps = max([abs(s.G[y, x]) for y in d for x in b]+[abs(s.Gc[y, x]) for y in c for x in a]+[1e-300]); K = len(b)+len(c); p = abs(len(b)-len(a))
        r *= (K**K if K else 1)*min(eps, 1.)**p
        if K:                                       # the sharper inequality of the proof, (c_1/K)^K / a^{2p}, with the best a on a grid
            v = np.logspace(-7, 7, 281); c1 = v*abs(s.G[np.ix_(d, b)]).sum()+abs(s.Gc[np.ix_(c, a)]).sum()/v+abs(s.G0[np.ix_(d, c)]).sum()+abs(s.G0[np.ix_(a, b)]).sum(); r2 *= ((c1/K)**K*v**(len(a)-len(b))).min()
    return l, math.sqrt(r), math.sqrt(r2)
def test(seed):
    rng = np.random.default_rng(seed); w1 = {2: 0., 3: 0., 4: 0.}; w2 = w3 = w4 = im = 0.; c1 = c2 = c3 = 0; used = 0
    for t in range(170):
        n = 3 if t < 130 else 4; A = rng.normal(size=(n, n))*rng.choice([.3, 1, 2])+(1j*rng.normal(size=(n, n)) if t % 2 else 0); A = (A+A.conj().T)/2
        U = rng.uniform(0, rng.choice([1, 6, 15]), size=n); J = np.triu(rng.exponential(size=(n, n)), 1)*(t % 3 == 0); J = J+J.T
        A = A+np.diag(U/2-rng.normal()*2+rng.normal(size=n)); beta = rng.choice([.3, 1, 4, 20]); s = System(A, A.conj(), U, J, None, beta, beta*rng.choice([0, 0, .3, .5]))
        f = rng.exponential(size=n)*(rng.random(n) < .75); g = rng.exponential(size=n)*(rng.random(n) < .75)
        if not f.any() or not g.any(): continue
        P = sum(a*b for a, b in zip(f, s.b)); Q = sum(a*b for a, b in zip(g, s.b)).T; r = min(np.count_nonzero(f), np.count_nonzero(g)); m = [1.]; Pk = Qk = s.one
        for k in range(1, r+1): Pk = Pk @ P; Qk = Qk @ Q; m.append(s.cor(Qk, Pk).real)
        if m[1] < 1e-6: continue
        used += 1; assert min(m) > -1e-10
        for k in range(2, r+1):
            if m[k] > 1e-10: w1[k] = max(w1[k], m[k]/(math.factorial(k)*math.prod(1-j/r for j in range(k))*m[1]**k)); c1 += 1
        co = [m[k]/math.factorial(k)**2/m[1]**k for k in range(r+1)]
        if r > 1 and co[-1] > 1e-9: z = np.roots(co[::-1]); im = max(im, max(abs(z.imag)/abs(z)))
        for _ in range(12):
            p, q = rng.integers(0, n+1, 2)
            if p+q == 0: continue
            S = [list(rng.choice(n, k, replace=False)) for k in (p, q, p, q)]; l, b = pure(s, *S)
            if b > 1e-9: w2 = max(w2, l/b); c2 += 1
        for _ in range(12):
            sets = []
            for _spin in range(2):
                p = int(rng.integers(-2, 3)); a = int(rng.integers(max(0, -p), n+1-max(0, p))); c = int(rng.integers(max(0, -p), n+1-max(0, p)))
                sets.append([list(rng.choice(n, k, replace=False)) for k in (a, a+p, c, c+p)])
            l, b, b2 = general(s, sets)
            if b2 > 1e-9: w3 = max(w3, l/b); w4 = max(w4, l/b2); c3 += 1
    print("systems %d; k pairs: %d cases, largest quotient k=2 %.4f, k=3 %.4f, k=4 %.4f; largest |Im|/|zero| %.1e" % (used, c1, w1[2], w1[3], w1[4], im))
    print("Theorem 2 (products of annihilators): %d cases, largest quotient %.4f" % (c2, w2)); print("Theorem 3 (extra creation operators and densities): %d cases, largest quotient %.4f; with the sharper bound of the proof %.4f" % (c3, w3, w4))
    ok = max(list(w1.values())+[w2, w3, w4]) <= 1+TOL and im < 1e-2; print("RESULT", "OK" if ok else "VIOLATION")
def ring(n, t=1.):
    A = np.zeros((n, n))
    for x in range(n): A[x, (x+1) % n] = A[(x+1) % n, x] = -t
    return A
if __name__ == "__main__":
    if sys.argv[1] == "test": test(int(sys.argv[2]))
    else:                                       # one hypothesis dropped, square of four sites, hopping 1, X = sites 0,1 -> Y = sites 2,3
        k = sys.argv[2]; one = np.eye(4); h = 3. if k == "field" else 0.; beta, mu, U = {"none": (4., -2., 2.), "field": (4., -2., 2.), "repulsion": (4., -2., -4.), "flux": (8., -.5, 2.)}[k]
        A = ring(4).astype(complex)
        if k == "flux": A[3, 0] *= 1j; A[0, 3] *= -1j            # a quarter of a flux quantum hc/e, felt alike by both spins
        s = System(A+(U/2-mu-h)*one, A+(U/2-mu+h)*one, [U]*4, beta=beta); bad = 0
        print("%s: U = %g, temperature 1/%g, mu = %g, field %g, electrons per site up %.3f down %.3f" % (k, U, beta, mu, h, *s.dens))
        for name, S in (("single electron 0 -> 2", ([2], [], [0], [])), ("pair on a bond (up 0, down 1) -> (up 2, down 3)", ([2], [3], [0], [1])), ("two up electrons (0,1) -> (2,3)", ([2, 3], [], [0, 1], [])), ("quartet (0,1) -> (2,3)", ([2, 3], [2, 3], [0, 1], [0, 1]))):
            l, b = pure(s, *S); print("   %-50s %.3e  bound %.3e  quotient %.3g" % (name, l, b, l/b)); bad += l > b*(1+TOL)
        print("RESULT", "VIOLATION" if bad else "OK")
