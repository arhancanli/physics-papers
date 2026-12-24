"""Set one, program 2. Floating point, tensor products with a cut per site, no part of a proof.
(a) the commutators in the proof of Lemma 4.1(b); (b) Section 8 on a triangle in a field: the weak measurement of P = sum f_x a_x + h.c., the means
(8.4), the energy after the measurement against the exact formula, the bound of the cost, and the chain of Lemma 8.1;
(c) coherent product states that crowd the bosons on few sites (amplitudes .03 to 30): Theorems 2.1 and 2.2 with z = 2 in the place of 6.
Control that must fail: the cost bound without the part that contains U (fixed state, U = 21)."""
import resource, sys, time
import numpy as np
rng = np.random.default_rng(2); t0 = time.time()


def ops(n, q):
    a = np.diag(np.sqrt(np.arange(1., q)), 1); I = np.eye(q); r = []
    for x in range(n):
        M = np.ones((1, 1))
        for y in range(n):
            M = np.kron(M, a if x == y else I)
        r.append(M)
    return r


# (a)
q = 14; a = ops(2, q); d = lambda f, M: np.diag(f(np.rint(np.diag(M.T@M)))); com = 0
keep = np.array([i//q < q-4 and i % q < q-4 for i in range(q*q)])
for k in (1, 2, 3, 4, 5):
    g = lambda n: (n+1.)**((k-1)/2)
    A = d(g, a[0])@a[0]; T1 = a[0].T@a[1]; T2 = a[1].T@a[0]; D = lambda n: (n+1.)**((k+1)/2)-n**((k+1)/2)
    e1 = T1@A-A@T1+a[1]@d(D, a[0]); e2 = T2@A-A@T2-a[1].T@d(lambda n: g(n+1)-g(n), a[0])@a[0]@a[0]
    com = max(com, abs(e1[:, keep]).max(), abs(e2[:, keep]).max(), abs((A.T@A-d(lambda n: n**k, a[0]))[:, keep]).max())
print('(a) commutators, largest error %.1e' % com, flush=True)
# (b)
q = 6; n = 3; a = ops(n, q); B = [(0, 1), (1, 2), (2, 0)]; z = 2; N = [x.T@x for x in a]; Nt = np.rint(np.diag(sum(N)))


def H(A, U, mu):
    M = sum(np.exp(1j*A[b])*a[x].T@a[y] for b, (x, y) in enumerate(B))
    return -M-M.conj().T+np.diag(sum(U/2*np.diag(m)*(np.diag(m)-1)-mu*np.diag(m) for m in N))


def gs(M, top):
    b = (9e9,)
    for k in range(top+1):
        i = np.nonzero(Nt == k)[0]; w, V = np.linalg.eigh(M[np.ix_(i, i)])
        if w[0] < b[0]:
            p = np.zeros(len(M), complex); p[i] = V[:, 0]; b = (w[0], p, k)
    return b


ex = lambda p, M: np.vdot(p, M@p)
err = errc = ratio = control = 0; worst = 9e9; cases = 0
for it in range(8):
    U = 21. if it == 0 else rng.uniform(3, 20); mu = 3. if it == 0 else rng.uniform(-1.8, -1.8+.45*U*rng.random())
    A = np.array([.5, -.3, .2]) if it == 0 else rng.uniform(-3, 3, 3)*rng.choice([.2, 1])
    HA = H(A, U, mu); EA, p, k = gs(HA, 5); E0, ps, k0 = gs(H(0*A, U, mu), 5)
    if k == 0 or k0 == 0 or k > 3:
        continue
    cases += 1
    f = np.array([.12, .1j, -.08]) if it == 0 else (rng.normal(size=n)+1j*rng.normal(size=n))*.1; sg = .6 if it == 0 else rng.uniform(.5, 1.)
    P = sum(f[x]*a[x] for x in range(n)); P = P+P.conj().T; lam, V = np.linalg.eigh(P); c = V.conj().T@p; zz = np.linspace(-7, 7, 121); dz = zz[1]-zz[0]
    nu = 1+(z+mu)/U; cm = (z+abs(mu))/4+U/2*(nu+1); C = z*(1+(2*z+mu)/U)+(U/2+z+mu)**2/U; K1 = (8*C/U)**.5
    psi1 = sum(a)@ps; psi1 /= np.linalg.norm(psi1); phi = (ps+psi1)/2**.5; m = ex(phi, a[0]).real; eps = ex(phi, H(0*A, U, mu)).real-E0
    kap = 1/(4*K1/m**2+32*z/(U*K1)); En = 0; zv = np.zeros(n, complex); gr = pr = z2 = 0
    for zq in zz:
        s = V@(np.exp(-(zq-lam)**2/4/sg**2)*(2*np.pi*sg**2)**-.25*c); q2 = np.vdot(s, s).real*dz
        if q2 < 1e-14:
            continue
        vv = np.array([ex(s, x) for x in a])*dz; En += ex(s, HA).real*dz; pr += q2; z2 += zq**2*q2; zv += zq*vv
        gr += sum(abs(vv[x]-np.exp(1j*A[b])*vv[y])**2 for b, (x, y) in enumerate(B))/q2
    P2 = ex(p, P@P).real; psiP = np.array([ex(p, P@x+x@P)/2 for x in a]); err = max(err, abs(zv-psiP).max(), abs(z2-P2-sg**2), abs(pr-1))
    t2 = 1/(4*sg**2); fo = sum(2*t2*(np.exp(1j*A[b])*f[x]*np.conj(f[y])).real*(-1) for b, (x, y) in enumerate(B))
    fo += sum(U/2*(4*t2*abs(f[x])**2*ex(p, N[x]).real+3*t2**2*abs(f[x])**4)-mu*t2*abs(f[x])**2 for x in range(n)); errc = max(errc, abs(En-EA-fo)/(1+abs(fo)))
    F2 = sum(abs(f)**2)/sg**2; ratio = max(ratio, (En-EA)/(cm*F2))
    if it == 0:
        control = (z+abs(mu))/4*F2-(En-EA)
    G = kap*sum(abs(psiP[x]-np.exp(1j*A[b])*psiP[y])**2 for b, (x, y) in enumerate(B))/(P2+sg**2)
    worst = min(worst, En-E0+eps-kap*gr, kap*gr-G)
print('(b) means: error %.1e; energy after the measurement against the formula: relative error %.1e; cost/bound <= %.2f; chain, smallest margin %.1e; cases %d; control without U: %.3f (must be < 0)' % (err, errc, ratio, worst, cases, control), flush=True)
# (c)
q = 4; n = 4; B = [(0, 1), (1, 2), (2, 3), (3, 0)]; a = ops(n, q); N = [x.T@x for x in a]; Nt = np.rint(np.diag(sum(N))); w1 = w2 = 9e9; used = 0
for it in range(8):
    U = rng.uniform(4, 20); mu = -1.9+rng.random()*.35*U; A = rng.uniform(-3, 3, 4)*rng.choice([.1, 1]); E0, ps, k0 = gs(H(0*A, U, mu), 3); EA, p, k = gs(H(A, U, mu), 3)
    if k0 in (0, 3) or k == 3:
        continue
    used += 1; psi1 = sum(a)@ps; psi1 /= np.linalg.norm(psi1); phi = (ps+psi1)/2**.5; m = ex(phi, a[0]).real; eps = ex(phi, H(0*A, U, mu)).real-E0
    C = z*(1+(2*z+mu)/U)+(U/2+z+mu)**2/U; K1 = (8*C/U)**.5; kap = 1/(4*K1/m**2+32*z/(U*K1))
    for t in range(3000):
        al = (rng.normal(size=4)+1j*rng.normal(size=4))*10**rng.uniform(-1.5, 1.3, 4)
        e = sum(U/2*abs(al)**4-mu*abs(al)**2)-2*sum((al[x].conj()*np.exp(1j*A[b])*al[y]).real for b, (x, y) in enumerate(B))
        gr = sum(abs(al[x]-np.exp(1j*A[b])*al[y])**2 for b, (x, y) in enumerate(B)); w1 = min(w1, (e-E0+eps)/(kap*gr))
        S = rng.random(4) < .5; w2 = min(w2, e-EA-sum((U/4*(abs(al)**4+abs(al)**2)-C)[S]))
print('(c) coherent states, %d fields: smallest left side/right side of Theorem 2.2 %.1f, smallest margin of Theorem 2.1 %.2f' % (used, w1, w2))
for k, v in (('commutators', com), ('means', err), ('formula', errc), ('cost', ratio), ('coherent', w1), ('control_cost', control)):
    print('VALUE', k, f'{v:.4g}')
ok = com < 1e-10 and err < 1e-5 and errc < 1e-3 and ratio <= 1 and worst > -1e-6 and cases >= 4 and w1 >= 1 and w2 >= 0 and used >= 3 and control < -.3
print('RESULT', 'PASS' if ok else 'FAIL', 'seconds', round(time.time()-t0), 'MB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//(2**20 if sys.platform == 'darwin' else 2**10))
sys.exit(0 if ok else 1)
