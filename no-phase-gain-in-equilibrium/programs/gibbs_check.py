# Random tests of Theorem 1 (F <= m - 4<Sz>^2/m), Proposition 2 (F <= beta sum |h| |<S>|), spins S, bosons; controls that must fail.
# Floating point, spectral formula for the quantum Fisher information. Usage: python3 -I -B gibbs_check.py
import numpy as np, resource, sys
rng = np.random.default_rng(20270101)
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r/1e6 if sys.platform == 'darwin' else r/1e3
def spin(tw):                                   # tw = 2S; basis n = 0..tw, Sz = n - S
    S = tw/2; n = np.arange(tw+1); up = np.diag(np.sqrt((n[:-1]+1)*(tw-n[:-1])), -1)
    return (up+up.T)/2, (up-up.T)/2j, np.diag(n-S)
def sites(tws):
    ops = []
    for i, t in enumerate(tws):
        L = int(np.prod([a+1 for a in tws[:i]])); R = int(np.prod([a+1 for a in tws[i+1:]]))
        ops.append([np.kron(np.kron(np.eye(L), o), np.eye(R)) for o in spin(t)])
    return ops
def fisher(H, beta, A):                         # F = 2 sum (p_a-p_b) tanh(beta(E_b-E_a)/2) |A_ab|^2
    E, V = np.linalg.eigh(H); p = np.exp(-beta*(E-E[0])); p /= p.sum()
    B = V.conj().T@A@V; d = np.subtract.outer(E, E)
    return 2*np.sum(np.subtract.outer(p, p)*np.tanh(-beta*d/2)*abs(B)**2), p, V
def mean(O, p, V): return float(np.real(np.einsum('ia,ij,ja,a->', V.conj(), O, V, p, optimize=True)))
cache = {}
def build(tws, J, K, hx, hy, u, D):
    k = tuple(tws)
    if k not in cache: cache[k] = sites(tws)
    o = cache[k]; m = len(tws); H = np.zeros_like(o[0][0], dtype=complex)
    for a in range(m):
        H += -hx[a]*o[a][0]-hy[a]*o[a][1]-u[a]*o[a][2]+D[a]*o[a][2]@o[a][2]
        for b in range(a):
            if J[a, b] or K[a, b]:
                H -= J[a, b]*np.real(o[a][0]@o[b][0]+o[a][1]@o[b][1])+K[a, b]*o[a][2]@o[b][2]
    return H, o
def draw(m, kind):
    lg = lambda s, *z: np.exp(s*rng.normal(size=z))
    J = np.tril(lg(1, m, m)*(rng.random((m, m)) < rng.choice([.5, .8, 1.])), -1)
    r = rng.uniform(-1, 1, (m, m)); e = rng.random((m, m)); r[e < .15] = 1; r[e > .85] = -1
    h = lg(1, m)*(rng.random(m) < .8)*np.exp(rng.normal()-1); hy = np.zeros(m); u = rng.normal(size=m)*rng.choice([0, .3, 1, 3])
    if kind == 'axis': r = 1+rng.exponential(1., (m, m))
    if kind == 'frustrated': J = J*rng.choice([-1, 1], (m, m))
    if kind == 'twisted': f = rng.uniform(0, 2*np.pi, m); h, hy = h*np.cos(f), h*np.sin(f)
    if kind == 'any': J = J*rng.choice([-1, 1], (m, m)); r = 4*r; f = rng.uniform(0, 2*np.pi, m); h, hy = h*np.cos(f), h*np.sin(f)
    return [J, J*r, h, hy, u, np.exp(rng.uniform(-2, 6))]
def value(x, tws, D=None):
    J, K, hx, hy, u, beta = x; m = len(tws); H, o = build(tws, J, K, hx, hy, u, np.zeros(m) if D is None else D)
    Sz = sum(a[2] for a in o); F, p, V = fisher(H, beta, Sz); M = sum(tws); s = mean(Sz, p, V)
    el = beta*sum(hx[i]*mean(o[i][0], p, V)+hy[i]*mean(o[i][1], p, V) for i in range(m))
    return F, M-4*s*s/M, el, M, beta*np.sum(np.hypot(hx, hy))/m
def climb(m, kind, steps):
    x = draw(m, kind); best = value(x, [1]*m)[0]/m; w = .5
    for _ in range(steps):
        y = [a.copy() if isinstance(a, np.ndarray) else a for a in x]; g = lambda a: a*np.exp(w*rng.normal(size=a.shape))
        r = np.divide(y[1], y[0], out=np.zeros_like(y[1]), where=y[0] != 0)+w*rng.normal(size=y[0].shape)*(y[0] != 0)
        y[0] = g(y[0]); y[2] = g(y[2]); y[3] = g(y[3]); y[4] = y[4]+w*rng.normal(size=m); y[5] = min(y[5]*np.exp(w*rng.normal()), 1e3)
        r = np.maximum(r, 1) if kind == 'axis' else np.clip(r, -1, 1); y[1] = y[0]*r
        if kind == 'twisted': f = .3*w*rng.normal(size=m); y[2], y[3] = y[2]*np.cos(f)-y[3]*np.sin(f), y[2]*np.sin(f)+y[3]*np.cos(f)
        v = value(y, [1]*m)[0]/m
        if v > best: x, best, w = y, v, min(1, 1.3*w)
        else: w = max(.02, .97*w)
    return best
ok = True
bad = 0; top = 0; low = 0; toplow = 0
for k in range(300):
    m = 2+k % 5; F, B, el, M, bh = value(draw(m, 'plane'), [1]*m); bad += F > B+1e-9*m; top = max(top, F/B)
    if bh > 2: low += 1; toplow = max(toplow, F/B)
print(f'Theorem 1, 300 random systems of 2-6 spins: violations {bad}, largest F/bound {top:.9f}; mean field > 2T in {low}, largest there {toplow:.9f}'); ok &= bad == 0
bad = 0; top = 0
for k in range(300):
    m = 2+k % 4; F, B, el, M, bh = value(draw(m, 'any'), [1]*m); bad += F > el+1e-9*m; top = max(top, F/max(el, 1e-300)) if el > 1e-9 else top
print(f'Proposition 2, 300 systems, couplings and field directions of every sign: violations {bad}, largest F/bound {top:.9f}'); ok &= bad == 0
c = max(climb(2+k % 3, 'plane', 400) for k in range(12)); print(f'climbing in the class, 12 starts: largest F/m {c:.9f}'); ok &= c < 1+1e-9
for kind in ('axis', 'frustrated', 'twisted'):
    c = max(climb(3+k % 2, kind, 400) for k in range(8)); print(f'CONTROL {kind}: climbing must exceed 1: F/m = {c:.4f}'); ok &= c > 1.0001
bad = 0; fail = 0
for k in range(200):
    tws = list(rng.choice([1, 2, 3, 4], rng.choice([1, 2, 3]))); m = len(tws); x = draw(m, 'plane'); D = np.exp(rng.normal(size=m))*(rng.random(m) < .7)
    F, B, *_ = value(x, tws, D); bad += F > B+1e-9*B; F, B, *_ = value(x, tws, -D); fail += F > B+1e-6*B
print(f'spins 1/2 to 2 with D >= 0, 200 systems: violations {bad}; CONTROL D <= 0: violations {fail}'); ok &= bad == 0 and fail > 0
bad = 0; used = 0; top = 0; c = 14; a = np.diag(np.sqrt(np.arange(1, c)), 1); n = np.diag(np.arange(c)*1.); I = np.eye(c)
for k in range(120):
    t, e1, e2, h1, h2 = np.exp(rng.normal(size=5)-.5); U = np.exp(rng.normal(size=2)*.7+.3); a1, a2 = np.kron(a, I), np.kron(I, a); n1, n2 = np.kron(n, I), np.kron(I, n)
    H = -t*(a1.T@a2+a2.T@a1)+U[0]/2*(n1@n1-n1)+U[1]/2*(n2@n2-n2)-rng.normal()*e1*n1+e2*n2-h1*(a1+a1.T)-h2*(a2+a2.T)
    F, p, V = fisher(H, np.exp(rng.uniform(-.5, 4)), n1+n2); P = (V**2)@p; P = P.reshape(c, c)
    if P[-2:].sum()+P[:, -2:].sum() > 1e-10: continue
    used += 1; N = mean(n1+n2, p, V); bad += F > 4*N*(1+1e-7); top = max(top, F/4/N)
print(f'bosons on two sites, U > 0, {used} systems with cut-off weight below 1e-10: violations {bad}, largest F/(4<N>) {top:.6f}'); ok &= bad == 0 and used > 40
print('ALL AS EXPECTED' if ok else 'NOT AS EXPECTED'); print(f'peak memory {peak():.0f} MB'); sys.exit(0 if ok else 1)
