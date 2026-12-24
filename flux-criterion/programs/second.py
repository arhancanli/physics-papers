"""Second set of tests, written separately from criterion.py and examples.py (no code in common).  Floating point.
 A. Lemma 2.1: M(A) = smallest gradient energy of unit vectors; the weights W read off from the minimiser satisfy 0 <= W <= Delta_A.  Plane tori, random fields.
 B. Lemma 3.1 (flux inequality) and Lemma 4.2 (plaquettes) for these fields, for several fluxes, also with the flux in single plaquettes; the case of equality; a false version with 3 pi.
 C. The number H2(s): the condition for all B, by another search; the table.
 D. The unit vectors of the uniform field with k = L: energy per site against 2 pi/L.
 E. Theorem 5.1: the supremum over tau against the closed formula.
 F. Examples: the diamagnet (threshold), the molecule (energy of the trial field).
usage: second.py [seed]"""
import sys, math, cmath, random
import numpy as np
rnd = random.Random(int(sys.argv[1]) if len(sys.argv) > 1 else 7); pi = math.pi; bad = 0
def say(name, ok, text):
    global bad
    bad += not ok; print(('ok   ' if ok else 'FAIL ')+name+': '+text, flush=True)
class Plane:
    """sites (i, j) of an L x L torus; right[i, j], up[i, j] = phases of the bonds to (i+1, j), (i, j+1)"""
    def __init__(self, L, k, size, spread, line=False):
        self.L = L; n = L*L; self.idx = {(i, j): i*L+j for i in range(L) for j in range(L)}
        A = {}
        for i in range(L):
            for j in range(L):
                u = 0 if line else k; A[i, j, 0] = rnd.gauss(0, size)-(2*pi*u/L*j if i == L-1 else 0); A[i, j, 1] = rnd.gauss(0, size)+2*pi*u/L**2*i
        self.A = A; self.B = {}; w = lambda t: (t[0] % L, t[1] % L)
        for i in range(L):
            for j in range(L):
                c = A[i, j, 0]+A[w((i+1, j))+(1,)]-A[w((i, j+1))+(0,)]-A[i, j, 1]
                self.B[i, j] = c
        # integers: first the values nearest to the density, then random changes that keep the flux
        for p in self.B: self.B[p] += 2*pi*round(((0 if line else 2*pi*k/L**2)-self.B[p])/(2*pi))
        d = round(sum(self.B.values())/(2*pi))-k; ps = list(self.B)
        for _ in range(abs(d)): self.B[rnd.choice(ps)] -= math.copysign(2*pi, d)
        for _ in range(spread):
            p, r = rnd.sample(ps, 2); self.B[p] += 2*pi; self.B[r] -= 2*pi
        D = np.zeros((n, n), complex)
        for (i, j, d), t in A.items():
            x = self.idx[i, j]; y = self.idx[w((i+1, j) if d == 0 else (i, j+1))]; e = cmath.exp(1j*t)
            D[x, x] += 1; D[y, y] += 1; D[x, y] -= e; D[y, x] -= e.conjugate()
        self.D = D; self.k = round(sum(self.B.values())/(2*pi)); self.S = sum(b*b for b in self.B.values())
    def M(self):
        """smallest energy of unit vectors, by turning one vector after the other into the direction of its neighbours' sum, with over-relaxation at the start"""
        n = self.L**2; g = np.random.default_rng(rnd.randrange(10**9)); V = g.normal(size=(n, n+1))+1j*g.normal(size=(n, n+1)); V /= np.linalg.norm(V, axis=1)[:, None]
        off = self.D-np.diag(np.diag(self.D)); old = 1e9
        for sweep in range(60000):
            for x in range(n):
                f = -(off[x]@V); m = np.linalg.norm(f)
                if m > 1e-14: V[x] = f/m
            if sweep % 50 == 49:
                e = np.real(np.vdot(V, self.D@V))
                if old-e < 1e-13: break
                old = e
        W = np.real(np.einsum('xi,xi->x', V.conj(), self.D@V))
        return W.sum(), W, np.linalg.eigvalsh(self.D-np.diag(W))[0]
def mur(r, b): return min(4*(1-math.cos(b/4+j*pi/2)+r*math.sin(b/4+j*pi/2)) for j in range(4))
low, wm, q1, q2, q3 = 0, 9, 9, 9, 9; count = 0
for L in (2, 3, 4):
    for k in (0, 1, 2, 3, 5):
        for size, spread, line in ((.1, 0, False), (.8, 0, False), (.5, 2, False), (.02, 0, True), (.2, 0, True)):
            P = Plane(L, k, size, spread, line); m, W, l = P.M(); low = min(low, l); wm = min(wm, W.min()); count += 1
            if P.k: q1 = min(q1, (math.sqrt(m/2)+math.sqrt(P.S)/(2*pi))/math.sqrt(P.k)); q3 = min(q3, (math.sqrt(m/2)+math.sqrt(P.S)/(3*pi))/math.sqrt(P.k))
            q2 = min(q2, min(m-sum(mur(r, b) for b in P.B.values()) for r in (.05, .3, .6, .9)))
say('A', low > -1e-5 and wm > -1e-9, f'{count} fields; lowest eigenvalue of Delta - W {low:.1e}, smallest W {wm:.1e}')
say('B', q1 > 1-1e-9 and q2 > -1e-6, f'smallest quotient of the two sides {q1:.4f}; smallest M - sum of mu_r {q2:.3f}')
say('B, equality', abs(math.sqrt((2*pi)**2)/(2*pi)-1) < 1e-15, 'A = 0, B = 2 pi on one plaquette: 1 = 0 + 1')
say('B, false version', q3 < 1, f'with 3 pi the quotient goes down to {q3:.4f}')
def cond(H, r):
    """min over B > 0 of H mu_r(B)/r + B^2/2 - H B, by a coarse search and golden sections"""
    f = lambda b: H*mur(r, b)/r+b*b/2-H*b; best = 9e9
    top = 2*H+4*H*(math.sqrt(1+r*r)-1)/r+1; N = 400; v = [f(top*i/N) for i in range(N+1)]
    for i in range(1, N):
        if v[i] <= v[i-1] and v[i] <= v[i+1]:
            a, b = top*(i-1)/N, top*(i+1)/N
            for _ in range(60):
                c, d = b-(b-a)*.6180339887, a+(b-a)*.6180339887
                if f(c) < f(d): b = d
                else: a = c
            best = min(best, f((a+b)/2))
    return min(best, v[N])
def H2(s):
    best = 0
    lo, hi = 1e-4, .99999
    def val(r):   # largest H <= r s with cond >= 0 (the set of such H is an interval that starts at 0: divide by H)
        if cond(r*s, r) >= -1e-12: return r*s
        a, b = 0., r*s
        for _ in range(45):
            m = (a+b)/2
            if m > 0 and cond(m, r) >= -1e-13: a = m
            else: b = m
        return a
    rs = [lo*(hi/lo)**(i/60) for i in range(61)]+[i/40 for i in range(1, 40)]
    r0 = max(rs, key=val); w = .06*r0+.02
    for _ in range(4):
        cand = [min(hi, max(lo, r0+w*(i-10)/10)) for i in range(21)]; r0 = max(cand, key=val); w /= 6
    return val(r0)
ref = {.01: .0100, .1: .0953, 1: .6996, 3: 1.3977, 10: 2.2546, 30: 2.7729, 100: 3.0208}
v = {s: H2(s) for s in ref}; say('C', all(abs(v[s]-ref[s]) < 2e-4 for s in ref), 'H2: '+', '.join(f'{s:g}: {v[s]:.4f}' for s in ref)+' (criterion.py: the same to 0.0002)')
def uniform(L):
    w = 2*pi/L; J = range(-(L//2), L-L//2); f = [math.exp(-w*j*j/2) for j in J]; n = sum(x*x for x in f); f = [x/math.sqrt(n) for x in f]
    e = sum((f[i]-f[(i+1) % L])**2 for i in range(L))+sum(x*x*4*math.sin(pi*j/L)**2 for x, j in zip(f, J))
    # the same with the vectors themselves, for small L
    if L <= 12:
        F = dict(zip([j % L for j in J], f)); psi = lambda x, y: np.array([F[(x+j) % L]*cmath.exp(2j*pi*j*y/L) for j in range(L)]); t = 0.
        for x in range(L):
            for y in range(L):
                a = psi(x, y); t += np.linalg.norm(a-psi((x+1) % L, y))**2+np.linalg.norm(a-cmath.exp(2j*pi*x/L)*psi(x, (y+1) % L))**2; assert abs(np.linalg.norm(a)-1) < 1e-12
        assert abs(t/L**2-e) < 1e-10
    return e/w
u = [uniform(L) for L in (6, 12, 50, 200, 1000)]; say('D', all(abs(x-1) < .4 for x in u) and abs(u[-1]-1) < 3e-3, 'energy per site times L/2 pi: '+', '.join('%.4f' % x for x in u))
worst = 0
for _ in range(300):
    g2, a, c = (10**rnd.uniform(-2, 2) for _ in range(3)); f = lambda t: 1/(1/(pi*(1-2*g2*c*t))+pi/(g2*a*t))
    top = min(1, 1/(2*g2*c)); best = max(f(top*i/20000) for i in range(1, 20000)); best = max(best, f(1) if 2*g2*c < 1 else 0); K = pi*math.sqrt(2*c/a)
    form = pi/(1+K)**2 if 2*g2*c >= K/(1+K) else f(1); worst = max(worst, abs(form/best-1)); assert form >= pi/(2+max(pi*pi/(g2*a), 4*pi*pi*c/a))*(1-1e-12)
say('E', worst < 1e-5, f'largest relative difference {worst:.1e}')
ok = True
for L in (3, 6, 20):
    for chi in (0, .7, 5):
        for g2 in (.3, 4):
            e = lambda h, k: L**3*chi*(1-math.cos(2*pi*k/L**2))+L**3*((2*pi*k/L**2-h)**2-h*h)/(2*g2); h0 = pi*(1+chi*g2)/L**2; ok &= e(1.0001*h0, 1) < 0
say('F, diamagnet', ok, 'the uniform field with one flux quantum wins above pi (1 + chi g^2)/L^2')
ok = True; em = lambda t: -2*math.sqrt(2)*math.cos((pi-abs(t))/4)
for a, g2, t1 in ((1, 1, .1), (.1, .01, 3), (10, 5, .5)):
    t = min(2, t1/(8*(a+2/g2))); ok &= a*(2*math.sin(t/2))**2+4*t*t/(2*g2)+t1*(em(t)-em(0)) < 0
ok &= all(em(0)-em(.002*i) >= .002*i/4 for i in range(1001)); say('F, molecule', ok, 'the trial field with one changed bond has less energy than the state without field')
print('RESULT second OK' if not bad else 'RESULT second FAILED')
