"""Exact diagonalisation of two small systems (floating point): the ring of 4 spins and the cube 2x2x2 (torus, every bond counted twice).
Tested: Gaussian domination with time-dependent shifts, exponential bound for increments, double commutator, bound for Gamma_k,
entropy inequality, lower and upper bound of Theorem 2.1 in finite volume. d is the dimension, 2d the number of bonds at a site."""
import resource, sys
import numpy as np, scipy.sparse as sp
rng = np.random.default_rng(20261225); bad = [0]; tested = [0]
G = lambda x: np.where(x > 1e-14, (1+x)*np.log1p(x)-x*np.log(np.maximum(x, 1e-300)), 0.)
def chk(name, ok, info=''):
    tested[0] += 1
    if not ok: bad[0] += 1; print('VIOLATED', name, info)
def lattice(kind):
    L, d = (4, 1) if kind == 'ring' else (2, 3)
    sites = [s for s in np.ndindex(*(L,)*d)]; ix = {s: i for i, s in enumerate(sites)}
    bonds = [(ix[s], ix[tuple((np.array(s)+np.eye(d, dtype=int)[a]) % L)]) for s in sites for a in range(d)]
    X = np.array(sites); K = 2*np.pi*X/L
    return X, bonds, K, np.cos(K).mean(axis=1), np.array([ix[tuple((np.array(s)+L//2) % L)] for s in sites]), d
def ops(S, n):
    D = int(2*S+1); m = S-np.arange(D); Sp = np.zeros((D, D))         # level j = number of bosons
    for j in range(1, D): Sp[j-1, j] = np.sqrt(S*(S+1)-m[j]*(m[j]+1))
    f = lambda A, x: sp.kron(sp.kron(sp.identity(D**x), sp.csr_matrix(A)), sp.identity(D**(n-1-x))).tocsr()
    return D, [[f(A, x) for x in range(n)] for A in ((Sp+Sp.T)/2, (Sp-Sp.T)/2, np.diag(m), np.diag(np.sqrt(np.arange(1, D)), 1))]   # S1, i S2, S3, a
def state(kind, S, T, h):
    X, bonds, K, gam, Q, d = lattice(kind); n = len(X); D, (S1, I2, S3, a) = ops(S, n)
    H = -h*sum(S3)
    for x, y in bonds: H = H-S1[x]@S1[y]-I2[x]@I2[y]-S3[x]@S3[y]
    H = H.tocsr(); st = (-1.)**X.sum(axis=1); ch = np.rint(2*sum(st[x]*S3[x].diagonal() for x in range(n))).astype(int); blocks = []
    for c in np.unique(ch): idx = np.where(ch == c)[0]; w, U = np.linalg.eigh(H[idx][:, idx].toarray()); blocks.append((idx, w, U))
    e0 = min(b[1][0] for b in blocks); Z = sum(np.exp(-(b[1]-e0)/T).sum() for b in blocks); ps = [np.exp(-(b[1]-e0)/T)/Z for b in blocks]
    ent = -sum((p[p > 1e-300]*np.log(p[p > 1e-300])).sum() for p in ps); rb = [(b[0], (b[2]*p)@b[2].T) for b, p in zip(blocks, ps)]
    ex = lambda A: sum(A[i][:, i].multiply(R).sum() for i, R in rb); fV = e0/n-T/n*np.log(Z)
    num = S*sp.identity(D**n)-S3[0]; n1, N = ex(num), ex(num@num)
    cq = np.array([n1+.5 if x == 0 else ex(a[0].T@a[x])+ex(a[0]@a[x]) for x in range(n)]); cs = np.array([ex(S1[0]@S1[x]) for x in range(n)])
    ph = np.cos(K@X.T); A = ph@cq; Gam = ph@cs/S; bound = G(np.sqrt(A*A[Q])-.5).sum(); chk('entropy inequality', ent <= bound+1e-9, (kind, S, T, h, ent, bound))
    chk('uncertainty relation', (np.sqrt(A*A[Q]) >= .5-1e-10).all()); hp = h/(2*d*(S+1)); r = 0.
    for k in range(n):
        if gam[k] < 1-1e-9:
            wk = 2*d*np.sqrt(max(1-gam[k]**2, 0)); y = 2*d*np.sqrt(S*(S+1)*(1-gam[k])*(1+gam[k]+hp))/(2*T)
            b = .5*np.sqrt(1+1/S)*np.sqrt((1+gam[k]+hp)/(1-gam[k])); r = max(r, Gam[k]*np.tanh(y)/b); chk('Gamma_k', Gam[k] <= b/np.tanh(y)+1e-9)
            if wk > 1e-9: chk('Gamma_k, spin-wave form', Gam[k] <= b/np.tanh(S*wk/2/T)+1e-9)
        v = ph[k]; B = sum(v[x]*S1[x] for x in range(n)); C = H@B-B@H; x, y = bonds[0]; J = ex(S3[x]@S3[y]+I2[x]@I2[y])
        lhs, rhs = ex(B@C-C@B), (v@v)*(2*d*(1+gam[k])*J+h*ex(S3[0])); chk('double commutator', abs(lhs-rhs) < 1e-8*(1+abs(rhs)))
    A0 = 2*d*S+h; w = np.sqrt(A0**2-(2*d*S*gam)**2); Ff = ((w-A0)/2+T*np.log1p(-np.exp(-w/T))).sum()/n
    lo = -d*S*S-h*S-3*d*N+Ff; chk('lower bound', fV >= lo-1e-9, (kind, S, T, h))
    nu = (A0/(2*w)/np.tanh(w/2/T)).mean()-.5; tail = (nu/(1+nu))**int(2*S+1); hh = -(1-tail)*np.log1p(-tail)-tail*np.log(tail)+tail*G(nu)
    up = -d*S*S-h*S+2*d*(nu+2*nu*nu)+T*hh+Ff; chk('upper bound', fV <= up+1e-9, (kind, S, T, h))
    x, y = bonds[0]; chk('bond inequality', abs(2*S*ex(a[x]@a[y])-ex(I2[x]@I2[y]+S1[x]@S1[y])) <= 2*N+1e-9)
    print('%s S=%.1f T=%.2f h=%.2f | entropy %.4f <= %.4f | Gamma/bound %.3f | %.4f <= f_V %.4f <= %.4f | <n^2> %.4f' % (kind, S, T, h, ent, bound, r, lo, fV, up, N), flush=True)
def dense(kind, S, h):
    X, bonds, K, gam, Q, d = lattice(kind); n = len(X); D, (S1, I2, S3, _) = ops(S, n)
    return n, d, bonds, gam, (sum(-S1[x]@S1[y]-I2[x]@I2[y]-S3[x]@S3[y] for x, y in bonds)-h*sum(S3)).toarray(), S1, S3
def domination(kind, S, T, h, a, trials, steps=3):
    n, d, bonds, gam, H, S1, S3 = dense(kind, S, h); Sd = [s.toarray() for s in (S1 if a == 1 else S3)]; I = np.eye(len(H))
    def Z(v):
        P = I
        for t in range(steps):
            M, c = H.copy(), 0.
            for x, y in bonds: dv = v[t, x]-v[t, y]; M -= dv*(Sd[x]-Sd[y]); c += dv*dv/2
            w, U = np.linalg.eigh(M); P = P@((U*np.exp(-(w+c)/T/steps))@U.T)
        return np.trace(P)
    Z0 = Z(np.zeros((steps, n))); best = 0.
    for j in range(trials):
        v = rng.normal(size=(steps, n))*10**rng.uniform(-2, .5); r = Z(v)/Z0
        for it in range(12):                                          # crude ascent
            u = v+rng.normal(size=v.shape)*.2*np.abs(v).max(); ru = Z(u)/Z0
            if ru > r: v, r = u, ru
        best = max(best, r)
    chk('Gaussian domination', best <= 1+1e-9, (kind, S, T, a, best)); print('domination %s S=%.1f T=%.2f a=%d: largest Z(v)/Z(0) = %.8f' % (kind, S, T, a, best), flush=True)
def increments(kind, S, T, h):
    n, d, bonds, gam, H, S1, S3 = dense(kind, S, h); w, U = np.linalg.eigh(H); w -= w[0]; b = 1/T; Z = np.exp(-w*b).sum(); r = 0.
    for Sa, hf in ((S1, h), (S3, 0.)):
        wa, Ua = np.linalg.eigh((Sa[0]-sum(Sa)/n).toarray()); e = lambda l: U.T@((Ua*np.exp(l*wa))@Ua.T)@U
        for l in (.1, .5, 1.5):
            R = (np.cosh(l*(1-2/n))-1)*2*d*S*(S+1)+(np.cosh(l*(1-1/n))-1)*hf*S+(n*d-2*d)*(np.cosh(2*l/n)-1)*S*(S+1)+(n-1)*(np.cosh(l/n)-1)*hf*S
            for t in (.05*b, .2*b, .5*b):
                val = np.einsum('ij,j,ji,i->', e(-l), np.exp(-t*w), e(l), np.exp(-(b-t)*w))/Z; r = max(r, np.log(val)/(t*R)); chk('increments', val <= np.exp(t*R)*(1+1e-9))
    print('increments %s S=%.1f T=%.2f h=%.1f: largest log ratio %.4f <= 1' % (kind, S, T, h, r), flush=True)
for S in (.5, 1, 1.5, 2, 2.5):
    for T in (.1*S, .5*S, S):
        for h in (.1, 1.): state('ring', S, T, h)
for T in (.05, .25, .5):
    for h in (.02, .5): state('cube', .5, T, h)
for a in (1, 3):
    for T in (.3, 1.): domination('ring', .5, T, .3, a, 25); domination('ring', 1., T, .3, a, 8)
    domination('cube', .5, .5, .2, a, 2)
for S, T in ((.5, .2), (.5, .5), (1, .3), (1, 1.), (1.5, 1.5)): increments('ring', S, T, .4)
increments('cube', .5, .5, .3)
print('inequalities and identities tested: %d, violated: %d' % (tested[0], bad[0])); print('RESULT ok' if not bad[0] else 'RESULT FAIL')
