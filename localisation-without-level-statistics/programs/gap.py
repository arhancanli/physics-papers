# Tests of the gap lemma (Lemma 4.1), of the one-variable inequality in its proof, of the comparison of Mangoubi and Vishnoi, and of Lemma 4.2.
# FLOATING POINT; illustration only, no part of a proof.   usage: python gap.py
import numpy as np, sys, resource
rng = np.random.default_rng(20261231); ok = True
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / (2**20 if sys.platform == 'darwin' else 2**10)
    if m > 280: sys.exit('memory stop')
    return m
def test(name, good, text):
    global ok; ok &= bool(good); print(('ok    ' if good else 'FAIL  ') + name + ': ' + text, flush=True); peak()
def control(name, passes, text):
    global ok; ok &= not passes; print('CONTROL ' + name + ': ' + text + (': ACCEPTED' if passes else ': refused'), flush=True)
def gue(N, m):                                   # density ~ exp(-|G|_2^2/2) on Hermitian N x N matrices
    X = rng.normal(size=(m, N, N)) + 1j*rng.normal(size=(m, N, N)); return (X + np.conj(np.swapaxes(X, 1, 2)))/2
def mingap(a, N, m, diagonal=False):
    out = []
    for _ in range(max(1, m//5000)):
        if diagonal: e = np.sort(a + rng.normal(size=(5000, N)), axis=1)
        else: e = np.linalg.eigvalsh(np.diag(a) + gue(N, 5000))
        out.append(np.diff(e, axis=1).min(1))
    return np.concatenate(out)
ps = np.array([1e-3, 3e-3, 1e-2])
def exponent(g): return np.polyfit(np.log(np.quantile(g, ps)), np.log(ps), 1)[0]
test('normalisation', abs(np.mean(np.sum(np.abs(gue(8, 4000))**2, axis=(1, 2)))/64 - 1) < .02, 'mean of |G|_2^2/N^2 is 1')
for N in (2, 3, 4, 8):                           # P(min gap(A+G)<x) <= 7e5 N^8 x^3 for every fixed A
    fam = {'zero': np.zeros(N), 'equidistant': 3.*np.arange(N), 'two blocks': np.repeat([0., 20.], [N - N//2, N//2]), 'one far': np.r_[np.zeros(N-1), 30.]}
    for nm, a in fam.items():
        if N == 2 and nm in ('two blocks', 'one far'): continue       # the two levels are far apart: no small gap occurs
        g = mingap(a, N, 100000); s = exponent(g); x = np.quantile(g, 1e-3)
        test('gap law N=%d A=%s' % (N, nm), 2.5 < s < 3.5 and 1e-3 <= 7e5*N**8*x**3, 'exponent %.2f, bound at the 0.001 quantile %.1e' % (s, 7e5*N**8*x**3))
s = exponent(mingap(np.zeros(4), 4, 100000, True))
control('diagonal noise instead of GUE has exponent 3', 2.5 < s < 3.5, 'exponent %.2f' % s)
def dominated(shrink=1.):                        # P(min gap(A+G)<q) <= P(min gap(G)<q)
    bad = 0; n = 0
    for N in (3, 4, 6):
        m = 40000; g0 = mingap(np.zeros(N), N, m); p = np.array([.003, .01, .1, .3, .5, .7, .9]); q = np.quantile(g0, p); se = np.sqrt(2*p*(1-p)/m)
        for a in (np.r_[np.zeros(N-1), 1.], np.r_[np.zeros(N-1), 30.], .3*np.arange(N), 2.*np.arange(N), 1.5*rng.normal(size=N)):
            g = shrink*mingap(a, N, m); d = np.array([(g < t).mean() for t in q]) - p; bad += int((d > 4*se).sum()); n += len(q)
    return bad, n
b, n = dominated(); test('comparison of gaps', b == 0, '%d quantiles, %d above the bound by more than 4 standard errors' % (n, b))
b, n = dominated(.8); control('comparison after shrinking the gaps by 0.8', b == 0, '%d of %d quantiles above' % (b, n))
low = 9.                                         # int_0^1 Q r^2 dr >= Q(0)/(384 d^6) for polynomials Q >= 0 on [0,1]
for d in (4, 8, 12, 16):
    x, wt = np.polynomial.legendre.leggauss(40); x = (x+1)/2; wt = wt/2
    for tr in range(400):
        r = rng.beta(.5, .5, size=d//2) if tr % 2 else np.sort(rng.uniform(0, 1, d//2))
        Q = lambda t: np.prod([(t-z)**2 for z in r], axis=0); low = min(low, float(np.sum(wt*Q(x)*x**2)/Q(np.array(0.)))*384*d**6)
test('one-variable inequality', low >= 1, '1600 polynomials, smallest ratio to the bound %.1f' % low)
def smin(V, N, M):                               # smallest singular value of Phi, times 2 sqrt N
    v = rng.normal(size=M) + 1j*rng.normal(size=M); v /= np.linalg.norm(v)
    W = (V @ np.kron(np.eye(N), v[:, None])).reshape(N, M, N); T = np.einsum('aix,biy->abxy', np.conj(W), W)
    return np.linalg.svd(T.reshape(N*N, N*N), compute_uv=False).min()*2*np.sqrt(N)
Qr = lambda n: np.linalg.qr(rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n)))[0]; w = 9.
for tr in range(60):
    N, M = 2**int(rng.integers(1, 4)), 2**int(rng.integers(1, 4)); U = np.kron(Qr(N), Qr(M)); h = gue(N*M, 1)[0]; h /= np.linalg.norm(h, 2)
    e, v = np.linalg.eigh(h); V = U @ (v*np.exp(1j*e*2*np.arcsin(.125)*.999)) @ v.conj().T; assert np.linalg.norm(V-U, 2) <= .25; w = min(w, smin(V, N, M))
test('Lemma 4.2, 60 unitaries at distance 1/4 from a product', w >= 1, 'smallest singular value times 2 sqrt N is %.2f' % w)
S = np.zeros((16, 16)); S[[4*j+i for i in range(4) for j in range(4)], [4*i+j for i in range(4) for j in range(4)]] = 1
z = smin(S, 4, 4); control('unitary that exchanges core and surroundings', z >= 1, 'smallest singular value times 2 sqrt N is %.2f' % z)
print('peak MB %.0f' % peak()); print('RESULT ok' if ok else 'RESULT FAILED'); sys.exit(0 if ok else 1)
