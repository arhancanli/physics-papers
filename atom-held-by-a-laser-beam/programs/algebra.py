# Tests of (2.2) and of the recursion (3.2)-(3.4), written independently of the other programs.  (i) the transformed Hamiltonian as an identity of differential operators at random points, 40 digits, mass ratio 4, spin left out;
# (ii) the recursion with RANDOM Hermitian matrices: V symmetric, and the defect equals the list of omitted products (completeness of the list).  Control: one wrong sign must be seen.
import os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
if __name__ == '__main__':
    guard()
    from mpmath import mp, mpf, mpc, exp, cos, sin
    import numpy as np, random
    mp.dps = 40; random.seed(7); rf = lambda s=1: mpf(random.uniform(-s, s))
    def identity(flip=1):
        me, mP = mpf(1)/mpf('0.8'), mpf(1)/mpf('0.2')          # kp = .8, ke = .2: m_e = 1/kp, m_p = 1/ke, reduced mass 1 (ratio 4, so that recoil terms are large)
        M = me+mP; ke, kp = me/M, mP/M; assert abs(1/me+1/mP-1) < mpf(10)**-35
        q = [rf(2) for _ in range(3)]; v = [rf(2) for _ in range(3)]; w = [rf(2) for _ in range(3)]; q2 = sum(x*x for x in q)
        pr = lambda v: [vi-qi*sum(a*b for a, b in zip(v, q))/q2 for vi, qi in zip(v, q)]
        a1, a2 = pr(v), pr(w); dot = lambda a, b: sum(x*y for x, y in zip(a, b))
        A = lambda x: [s*cos(dot(q, x))+c*sin(dot(q, x)) for s, c in zip(a1, a2)]
        gradrA = lambda r, R: [dot(r, [-s*sin(dot(q, R))+c*cos(dot(q, R)) for s, c in zip(a1, a2)])*qi for qi in q]       # grad_R (r.A(R))
        cc = [mpc(rf(), rf()) for _ in range(6)]; Q = [[rf(.3) for _ in range(6)] for _ in range(6)]
        f = lambda X: exp(sum(c*x for c, x in zip(cc, X))-sum((x**2)/3 for x in X)+1j*sum(Q[i][j]*X[i]*X[j] for i in range(6) for j in range(6)))
        Rr = lambda X: ([ke*X[i]+kp*X[i+3] for i in range(3)], [X[i]-X[i+3] for i in range(3)])
        U = lambda X: (lambda R, r: exp(-1j*dot(r, A(R))))(*Rr(X))
        h = mpf(10)**-9
        def d(F, X, i): Y = list(X); Z = list(X); Y[i] += h; Z[i] -= h; return (F(Y)-F(Z))/(2*h), (F(Y)+F(Z)-2*F(X))/h**2
        X = [rf() for _ in range(6)]; xe, xp = X[:3], X[3:]; R, r = Rr(X)
        g = lambda X: U(X)*f(X); D = [d(g, X, i) for i in range(6)]; Ae, Ap = A(xe), A(xp)
        lhs = (sum(-D[i][1]-2j*Ae[i]*D[i][0] for i in range(3))+dot(Ae, Ae)*g(X))/(2*me)+(sum(-D[i+3][1]+2j*Ap[i]*D[i+3][0] for i in range(3))+dot(Ap, Ap)*g(X))/(2*mP); lhs /= U(X)
        # right side in the variables (R, r)
        F2 = lambda Y: f([Y[i]+kp*Y[i+3] for i in range(3)]+[Y[i]-ke*Y[i+3] for i in range(3)]); Y = R+r; E = [d(F2, Y, i) for i in range(6)]
        AR, gr = A(R), gradrA(r, R); ae = [a-b-ke*c for a, b, c in zip(Ae, AR, gr)]; ap = [a-b+flip*kp*c for a, b, c in zip(Ap, AR, gr)]
        ab = [kp*a+ke*b for a, b in zip(ae, ap)]; diff = [a-b for a, b in zip(ae, ap)]; F0 = F2(Y)
        # w^P = (1/M)[diff.P + (1/2)(-i div_R diff)],  div_R diff = -div_R grad_R (r.A) = +q^2 r.A(R)
        rhs = -sum(E[i][1] for i in range(3))/(2*M)-sum(E[i+3][1] for i in range(3))/2+sum(ab[i]*(-1j)*E[i+3][0] for i in range(3))+(kp*dot(ae, ae)+ke*dot(ap, ap))/2*F0
        rhs += (sum(diff[i]*(-1j)*E[i][0] for i in range(3))-mpf(1)/2*1j*q2*dot(r, AR)*F0)/M
        return abs(lhs-rhs)/abs(lhs)
    print('(2.2) minimal coupling = K + p^2/2 + w_2 + w_4 + w^P: largest relative defect at 12 random points %.1e (difference step 1e-9); control with the wrong sign in a_p: %.1e' % (max(identity() for _ in range(12)), identity(-1)))
    # (ii)
    rng = np.random.default_rng(11); ne, nR = 4, 5; n0 = ne*nR
    def rnd(s): a = rng.normal(size=(n0, n0))+1j*rng.normal(size=(n0, n0)); return s*a/np.linalg.norm(a, 2)
    def H(a): return (a+a.conj().T)/2
    om = .31; e = np.array([0, 3., 3.4, 4.1]); hc = np.kron(np.diag(e), np.eye(nR)); K0 = rng.normal(size=(nR, nR))+1j*rng.normal(size=(nR, nR)); K0 = .02*H(K0); K = np.kron(np.eye(ne), K0)
    u = np.kron(np.eye(ne)[:, :1], np.eye(nR)); Pp = np.eye(n0)-u@u.T
    a = rnd(.05); a = a-u@(u.T@a@u)@u.T                           # W_1 has no mean in u (used: V_1 = 0, <u|T_1> = 0)
    c2, cP, c4 = rnd(.02), rnd(.02), rnd(.01); W = {1: {1: a, -1: a.conj().T}, 2: {1: c2, -1: c2.conj().T}, 4: {2: c4, -2: c4.conj().T, 0: H(rnd(.02))}}; wP = {1: cP, -1: cP.conj().T}
    mul = lambda A, B: (lambda C: [C.__setitem__(p+q, C.get(p+q, 0)+x@y) for p, x in A.items() for q, y in B.items()] and C)({})
    def acc(C, A, s=1):
        for m, x in A.items(): C[m] = C.get(m, 0)+s*x
    adj = lambda A: {-m: x.conj().T for m, x in A.items()}
    for N, N1 in ((4, 2), (6, 3), (6, 5)):
        T = {(0, 0): {0: u.astype(complex)}}; V = {}; orders = [(n, 0) for n in range(1, N+1)]+[(n, 1) for n in range(1, N1+1)]; asym = 0
        def Y(n, l, TT, VV):
            y = {}
            for j in (1, 2, 4):
                if (n-j, l) in TT: acc(y, mul(W[j], TT[n-j, l]))
            if l and (n-2, l-1) in TT: acc(y, mul(wP, TT[n-2, l-1]))
            if l and (n, l-1) in TT: acc(y, {m: K@x-x@K0 for m, x in TT[n, l-1].items()})
            for (i, li), x in TT.items():
                if i >= 1 and (n-i, l-li) in VV: acc(y, mul(x, {0: VV[n-i, l-li]}), -1)
            return y
        for n, l in orders:
            y = Y(n, l, T, V); v = u.T@y.get(0, np.zeros((n0, nR))); V[n, l] = v; asym = max(asym, np.linalg.norm(v-v.conj().T))
            tau = np.zeros((nR, nR), complex)
            for (j, lj), x in T.items():
                if 0 < j < n and (n-j, l-lj) in T: tau = tau-.5*mul(adj(x), T[n-j, l-lj]).get(0, 0)
            t = {}
            for m, z in y.items():
                den = np.repeat(e, nR)-m*om; q = -(Pp@z)/np.where(np.repeat(e, nR) == 0, 1, den)[:, None]; t[m] = q+u@(tau if m == 0 else u.T@z/(m*om))
            T[n, l] = t
        full = {}; [acc(full, x) for x in T.values()]; h = K0+sum(V.values()); dfl = {}
        acc(dfl, {m: m*om*x-hc@x-K@x+x@h for m, x in full.items()}); [acc(dfl, mul(W[j], full), -1) for j in W]; acc(dfl, mul(wP, full), -1)       # (i d_t - H)T + T h = - Res
        res = {}; kept = set(orders)|{(0, 0), (0, 1)}
        for (n, l), x in T.items():
            for j in W:
                if (n+j, l) not in kept: acc(res, mul(W[j], x))
            if (n+2, l+1) not in kept: acc(res, mul(wP, x))
            if (n, l+1) not in kept: acc(res, {m: K@z-z@K0 for m, z in x.items()})
            for (j, lj), v in V.items():
                if n >= 1 and (n+j, l+lj) not in kept: acc(res, {m: z@v for m, z in x.items()}, -1)
        nn = lambda A: sum(np.linalg.norm(x) for x in A.values()); acc(dfl, res); r0 = nn(res)
        print('N=%d N1=%d: asymmetry of all V_{n,l} %.1e (norm of V_{2,1} %.1e); |defect + Res| %.1e against |Res| %.1e' % (N, N1, asym, np.linalg.norm(V[2, 1]), nn(dfl), r0))
    print('RESULT algebra done')
