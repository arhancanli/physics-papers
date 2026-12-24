# Tests of the lemmas on cells and of one renormalisation step, floating point, numpy only. This does not verify the proofs.
# Usage: python3 check_cells.py [control]     (control: two false variants, which must be refuted)
import sys, math, itertools, resource
import numpy as np
CONTROL = 'control' in sys.argv[1:]
rng = np.random.default_rng(20261225)
bad = 0
def report(name, value, ok):
    global bad
    good = (not ok) if CONTROL else ok
    bad += not good
    print('%-66s %11.3e  %s' % (name, value, ('REFUTED as it must be' if good else 'NOT REFUTED') if CONTROL else ('ok' if good else 'FAILED')))
def ring(N):
    r = np.arange(N); c = np.ones(N); c[1:] = -np.log(N/np.pi*np.sin(np.pi*r[1:]/N)); return c[(r[:, None]-r[None, :]) % N]
def Gamma(b, kappa1):
    y = np.arange(b//4, 3*b//4); s = (y+.5)/b; d = np.abs(s[:, None]-s[None, :])
    T = -np.log(np.where(d > 0, d, 1)); np.fill_diagonal(T, 1+math.log(b))
    G0 = T+kappa1*(1+np.minimum(s[:, None], s[None, :])); p = G0.mean(1); t = 1-(p-p.mean()); return G0+np.outer(t, t)

# 1. Lemma on the levels: lowest eigenvalue of (right side minus left side) on the neutral vectors (q, r)
def levels(b, Nn, n, kappa1, Kb):
    N0 = b**n*Nn; G = Gamma(b, kappa1); inner = np.arange(b//4, 3*b//4)
    S0 = [x for x in range(N0) if all(b//4 <= x//b**j % b < 3*b//4 for j in range(n))]; m = len(S0)
    E = np.zeros((N0, m)); E[S0, np.arange(m)] = 1
    qpart = np.hstack((E, np.zeros((N0, N0)))); rpart = np.hstack((np.zeros((N0, m)), np.eye(N0)))
    H = -(qpart+rpart).T@ring(N0)@(qpart+rpart)
    for j in range(n):
        A = np.zeros((N0//b**j, N0)); A[np.arange(N0)//b**j, np.arange(N0)] = 1; qj = A@qpart; rj = A@rpart
        H += Kb*rj.T@rj
        for i in range(N0//b**(j+1)): x = qj[b*i+inner]; H += x.T@G@x
    A = np.zeros((Nn, N0)); A[np.arange(N0)//b**n, np.arange(N0)] = 1; u = A@(qpart+rpart); H += u.T@ring(Nn)@u
    one = np.ones(m+N0)/math.sqrt(m+N0); P = np.eye(m+N0)-np.outer(one, one)
    return np.linalg.eigvalsh(P@H@P+np.outer(one, one)*1e3)[0]      # the direction (1,1) is moved away
cases = ((8, 4, 1, 1.5, 20),) if CONTROL else ((8, 4, 1, 1.5, 200), (8, 8, 1, 1.5, 200), (8, 4, 2, 1.5, 200), (16, 4, 1, 1.5, 400))
e = min(levels(*c) for c in cases)
report('1. levels: lowest eigenvalue, b = 8, 16, one and two steps', e, e > -1e-8)

# 2. One step of the renormalisation, b_0 = 4 sites, random Gamma >= 0 with equal row sums: the bound of the proof
def step(A, zeta, G, Q, third=True):
    b0 = len(G); q = np.array(list(itertools.product(range(-Q, Q+1), repeat=b0)), float); s = q.sum(1).astype(int)
    lw = np.abs(q).sum(1)*math.log(zeta)-A*(q*q-np.abs(q)).sum(1)/2-.5*np.einsum('ij,jk,ik->i', q, G, q)
    F = np.array([np.exp(lw[s == m]).sum() for m in range(0, b0+3)]); g = G.diagonal().max(); out = []
    for m in range(1, b0+2):
        bound = 3*b0*b0*math.exp(g)+(math.exp(A+g)/b0**2 if third and m % b0 == 0 else 0)
        out.append(math.log(bound*F[m-1]*F[m+1]/F[m]**2))
    return min(out)
low = 9e9
for trial in range(30):
    X = rng.normal(size=(4, 4)); P = np.eye(4)-.25; G = P@X@X.T@P*rng.uniform(.05, 1)+rng.uniform(0, .5)
    A = 25. if CONTROL else rng.uniform(1, 8); low = min(low, step(A, .05, G, 4, not CONTROL))
report('2. one step: smallest log(bound F_{m-1}F_{m+1}/F_m^2), 30 cases', low, low >= 0)

# 3. The images in the proof: weights and multiplicities, b_0 = 4, charges -2..2
if not CONTROL:
    X = rng.normal(size=(4, 4)); P = np.eye(4)-.25; G = P@X@X.T@P*.4+.2; A = 2.; zeta = .1; g = G.diagonal().max(); viol = 0; worst = 0
    lh = lambda k: abs(k)*math.log(zeta)-A*(k*k-abs(k))/2
    LW = lambda q: sum(lh(k) for k in q)-.5*np.dot(q, G@np.array(q))
    allq = list(itertools.product(range(-2, 3), repeat=4))
    for m in (1, 2, 4):
        S = [q for q in allq if sum(q) == m]; n1 = {}; n2 = {}
        for q in S:
            for r in S:
                if q != r:
                    u = np.subtract(q, r); w = G@u; x = max((x for x in range(4) if u[x]), key=lambda x: u[x]*w[x]); viol += u[x]*w[x] < -1e-12
                    a, c = (list(q), list(r)) if u[x] > 0 else (list(r), list(q)); a[x] -= 1; c[x] += 1; n = n1
                elif len(set(q)) > 1:
                    w = G@np.array(q); best = [(w[x]-w[y], x, y) for x in range(4) for y in range(4) if q[x] > m/4 > q[y]]; d, x, y = max(best); viol += d < -1e-12
                    a, c = list(q), list(q); a[x] -= 1; c[y] += 1; n = n2
                else: continue
                viol += LW(a)+LW(c) < LW(q)+LW(r)-g-1e-9; key = (tuple(a), tuple(c)); n[key] = n.get(key, 0)+1
        worst = max(worst, max(n1.values())/8, max(n2.values())/16 if n2 else 0)
    report('3. images: number of violated weight bounds', viol, viol == 0)
    report('4. images: largest multiplicity / allowed multiplicity', worst, worst <= 1)
print('largest memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
print('RESULT', 'PASS' if bad == 0 else 'FAIL'); sys.exit(bad != 0)
