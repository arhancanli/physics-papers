# Zeros of P_T(z) with 40 digits (Lemma 2), the gate lemma (Lemma 1), and the numbers of Table 1. Usage: python3 -I -B zeros_and_table.py
import mpmath as mp, numpy as np, random, resource, sys
from math import comb
mp.mp.dps = 40; random.seed(7); ok = True
def peak():
    r = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r/1e6 if sys.platform == 'darwin' else r/1e3
def ham(m, easy=False, twist=False):            # configurations are bit masks, occupied = up
    N = 1 << m; H = mp.matrix(N, N)
    u = [mp.mpf(random.gauss(0, 1)) for _ in range(m)]; h = [mp.mpf(random.expovariate(1)) for _ in range(m)]
    f = [random.choice([-1, 1]) if twist else 1 for _ in range(m)]
    P = [(a, b) for a in range(m) for b in range(a) if random.random() < .8]; J = {p: mp.mpf(random.expovariate(.5)) for p in P}
    K = {p: J[p]*(mp.mpf(random.uniform(1.5, 3)) if easy else mp.mpf(random.choice([-1, 1, random.uniform(-1, 1)]))) for p in P}
    for s in range(N):
        z = [mp.mpf((s >> a & 1))-mp.mpf(1)/2 for a in range(m)]
        H[s, s] = -sum(u[a]*z[a] for a in range(m))-sum(K[p]*z[p[0]]*z[p[1]] for p in P)
        for a in range(m): H[s ^ (1 << a), s] -= f[a]*h[a]/2
        for a, b in P:
            if (s >> a & 1) != (s >> b & 1): H[s ^ (1 << a) ^ (1 << b), s] -= J[a, b]/2
    return H
def zeros(H, m, beta):                          # for every T: largest |Im|/|z| of the zeros of P_T, and the largest real part
    X = mp.expm(-beta*H/2); im = mp.mpf(0); re = mp.mpf(-1)
    for T in range(1 << m):
        c = [mp.mpf(0)]*(m+1)
        for s in range(1 << m): c[bin(s).count('1')] += X[s, T]**2
        for r in mp.polyroots(c[::-1], maxsteps=400, extraprec=200): im = max(im, abs(mp.im(r))/abs(r)); re = max(re, mp.re(r))
    return im, re
for name, kw, want in (('J >= |K|, h >= 0', {}, True), ('CONTROL K > J', {'easy': True}, False), ('CONTROL fields of both signs', {'twist': True}, False)):
    res = [zeros(ham(3+k % 2, **kw), 3+k % 2, mp.mpf(random.choice([.3, 1, 3]))) for k in range(10)]
    w = max(r[0] for r in res); good = (w < mp.mpf(10)**-15 and max(r[1] for r in res) < 0); ok &= good == want
    print(f'{name}: 10 systems, all T: largest |Im z|/|z| = {mp.nstr(w, 3)}; all zeros real and negative: {good}')
mism = 0
for _ in range(2000):                           # gate lemma: eigenvalues of the symbol against the condition J >= |K|
    J = random.random()*2; K = random.uniform(-3, 3); A, B, C = np.exp(K/2), np.cosh(J/2), np.sinh(J/2)
    M = np.array([[0, A, B, C], [A, 0, C, B], [B, C, 0, A], [C, B, A, 0]]); mism += (np.sum(np.linalg.eigvalsh(M) > 1e-12) == 1) != (abs(K) <= J)
print(f'gate lemma: 2000 random pairs (J, K), one positive eigenvalue exactly for |K| <= J: mismatches {mism}'); ok &= mism == 0
def spin(tw):
    n = np.arange(tw+1); up = np.diag(np.sqrt((n[:-1]+1.)*(tw-n[:-1])), -1); return (up+up.T)/2, (up-up.T)/2j, np.diag(n-tw/2)
def sld(blocks, As):                            # F from L: rho L + L rho = 2 i [rho, A]; blocks = (H - common, multiplicity) at beta
    E0 = min(np.linalg.eigvalsh(h)[0] for h, _ in blocks); Z = 0; Fs = []
    for h, g in blocks:
        E, V = np.linalg.eigh(h); p = np.exp(-(E-E0)); Z += g*p.sum(); Fs.append((p, V, g))
    res = []
    for A in As:
        F = 0; x = 0; x2 = 0
        for (p, V, g), a in zip(Fs, A):
            q = p/Z; B = V.conj().T@a@V; s = np.add.outer(q, q); L = np.where(s > 1e-300, 2j*np.subtract.outer(q, q)*B/np.where(s > 1e-300, s, 1), 0)
            F += g*np.real(np.trace(np.diag(q)@L@L)); x += g*np.sum(q*np.real(np.diag(B))); x2 += g*np.sum(q*np.real(np.diag(B@B)))
        res.append((F, x, x2-x*x))
    return res
def report(name, m, blocks, ops):
    r = sld(blocks, ops); print(f'{name}: F/m about z {r[2][0]/m:.4f}, y {r[1][0]/m:.4f}, x {r[0][0]/m:.4f}; 4VarSz/m {4*r[2][2]/m:.4f}; <Sx>/(m/2) {2*r[0][1]/m:.4f}; m VarSy/<Sx>^2 {m*r[1][2]/max(r[0][1]**2,1e-99):.4f}'); return r
def collective(m, D, h, T):                     # complete graph: H = -(J/m) sum_pairs + D Sz^2 - h Sx, J = 1, in all sectors S
    bl = []; ops = [[], [], []]
    for tw in range(m % 2, m+1, 2):
        x, y, z = spin(tw); S = tw/2; k = (m-tw)//2; g = comb(m, k)-(comb(m, k-1) if k else 0)
        H = -(S*(S+1)*np.eye(tw+1)-z@z)/(2*m)+D*z@z-h*x; bl.append((H/T, g)); [o.append(v) for o, v in zip(ops, (x, y, z))]
    return bl, ops
for h, T in ((.01, .02), (.01, .002), (.1, .02)): r = report(f'complete graph, m = 40, K = 0, h = {h}, T = {T}', 40, *collective(40, 0, h, T)); ok &= r[2][0] <= 40 and r[1][0] > 40
for m, bh in ((100, .1), (100, 6), (100, 40)):   # elementary bound of Proposition 2: beta h <Sx>
    x, y, z = spin(m); r = report(f'm = {m} spins locked to S = m/2 (K = J), h/T = {bh}', m, [(-bh*x, 1)], [[x], [y], [z]]); print(f'    elementary bound / m: {bh*r[0][1]/m:.4f}'); ok &= r[2][0] <= min(m, bh*r[0][1])*(1+1e-9)
def pinned(a, b, J, h):                          # T = 1: a spins locked in a strong field h, coupled by J (K = J) to b locked spins without field
    xa, ya, za = spin(a); xb, yb, zb = spin(b); A, B = np.eye(a+1), np.eye(b+1); xa = np.kron(xa, B); Sz = np.kron(za, B)+np.kron(A, zb)
    H = -J*(xa@np.kron(A, xb)+np.real(np.kron(ya, yb))+np.kron(za, zb))-h*xa; E, V = np.linalg.eigh(H); p = np.exp(-(E-E[0])); p /= p.sum()
    C = V.T@Sz@V; F = 2*np.sum(np.subtract.outer(p, p)*np.tanh(-np.subtract.outer(E, E)/2)*C**2); w = (V**2)@p; d = np.diag(Sz); M = a+b
    return F/M, 4*(w@d**2-(w@d)**2)/M, h*np.sum((V*(xa@V))@p)/M
for a, b, J, h in ((10, 50, .02, 200), (10, 50, .3, 200), (10, 50, 2, 200)):
    F, v, e = pinned(a, b, J, h); ok &= F <= 1 and e > 1
    print(f'{b} spins without field held by {a} spins in a field h/T = {h}, J/T = {J}: F/m {F:.4f}, 4VarSz/m {v:.4f}, elementary bound/m {e:.3f}')
def pulse(N, L, f):                              # ground state for Omega = 1, then Omega -> f at fixed chi = L/N; largest F(Sz)/N
    x, y, z = spin(N); V = np.linalg.eigh(-x+L/N*z@z)[1][:, 0]; E, W = np.linalg.eigh(-f*x+L/N*z@z); c = W.T@V; d = np.diag(z); best = (0, 0)
    for t in np.linspace(0, np.pi/f, 2001): q = abs(W@(np.exp(-1j*E*t)*c))**2; best = max(best, (4*(q@d**2-(q@d)**2)/N, f*t/np.pi))
    return best
q = pulse(100, 99, 100.); print(f'two-mode condensate, N = 100, N chi = 99: sudden step Omega = 1 -> 100: largest F(Sz)/N = {q[0]:.4f} after Omega t/pi = {q[1]:.3f}'); ok &= q[0] > 1
for N, L, T in ((100, 99, .01), (100, 99, 5), (100, -1.05, .01)):  # two-mode condensate, chi = L/N, Omega = 1, temperature T
    x, y, z = spin(N); r = report(f'two-mode condensate, N = {N}, N chi/Omega = {L}, T/Omega = {T}', N, [((-x+L/N*z@z)/T, 1)], [[x], [y], [z]]); ok &= (r[2][0] <= N) == (L > 0)
for n, k, h in ((6, 6, .06), (8, 3, .1), (14, 2, .2)):   # complete bipartite graph K_{n,n}, J_z = -k J, ground state (positive, so both halves have spin n/2)
    x, y, z = spin(n); I = np.eye(n+1); xa, za, xb, zb = np.kron(x, I), np.kron(z, I), np.kron(I, x), np.kron(I, z); yy = np.real(np.kron(y, y)); Sz = np.diag(za+zb); m = 2*n; best = (0,)
    def f(u, h):
        E, V = np.linalg.eigh(-(xa@xb+yy)+k*za@zb-h*(xa+xb)-u*(za+zb)); v = V[:, 0]**2; s = v@Sz; return 4*(v@Sz**2-s*s)/(m-4*s*s/m), 4*(v@Sz**2-s*s)/m, u, h, E[1]-E[0]
    for hh in (h/2, h, 2*h):
        us = np.linspace(.5*n*.9, k*n/2*1.05, 60); w = us[1]-us[0]
        for _ in range(4): b = max(f(u, hh) for u in us); us = np.linspace(b[2]-w, b[2]+w, 25); w /= 10
        best = max(best, b)
    print(f'CONTROL K = -{k} J on K_(n,n), m = {m}, ground state: F/bound {best[0]:.4f}, F/m {best[1]:.4f} at u = {best[2]:.6f}, h = {best[3]}, gap {best[4]:.4g}')
    if k == 6: ok &= best[0] > 1
print('ALL AS EXPECTED' if ok else 'NOT AS EXPECTED'); print(f'peak memory {peak():.0f} MB'); sys.exit(0 if ok else 1)
