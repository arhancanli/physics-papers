# Tests of single lemmas on small systems, floating point, numpy only. This does not verify the proofs.
# Usage: python3 check_small_systems.py [control]     (control: three false variants, which must be refuted)
import sys, math, itertools, resource
import numpy as np
CONTROL = 'control' in sys.argv[1:]
rng = np.random.default_rng(20261224)
bad = 0
def report(name, value, ok):
    global bad
    good = (not ok) if CONTROL else ok
    bad += not good
    print('%-66s %11.3e  %s' % (name, value, ('REFUTED as it must be' if good else 'NOT REFUTED') if CONTROL else ('ok' if good else 'FAILED')))

def Cs(N, r):
    r = r % N
    return 1.0 if r == 0 else -math.log(N/math.pi*math.sin(math.pi*r/N))

# 1. Solvable model: normalisation and charge correlations by enumeration against the Pfaffian formulas
def solvable(N, zeta):
    z = zeta*math.exp(-.5)
    C = np.array([[Cs(N, i-j) for j in range(N)] for i in range(N)])
    Z = 0.0; Q = np.zeros((N, N))
    for q in itertools.product((-1, 0, 1), repeat=N):
        if sum(q): continue
        q = np.array(q, float); W = zeta**np.abs(q).sum()*math.exp(-.5*q@C@q); Z += W; Q += W*np.outer(q, q)
    Q /= Z
    p = math.pi*(2*np.arange(N)+1)/N
    sign = -1 if CONTROL else 1                                  # control: wrong sign in the denominator
    cot = np.where(np.abs(p-math.pi) < 1e-12, 0, np.cos(p/2)/np.sin(p/2))
    Zf = math.sqrt(np.prod(1+2*z*z*(math.pi-p)*cot))
    err = abs(Z/Zf-1) if not CONTROL else 0
    for r in range(1, N):
        G = np.sum(np.sin(p*r)*cot/(1+sign*2*z*z*(math.pi-p)*cot))/N
        err = max(err, abs(Q[0, r]+2*z*z/(N/math.pi*math.sin(math.pi*r/N))*G))
    return err
e = max(solvable(N, zt) for N in (4, 5, 6, 7) for zt in (.1, .3, .5))
report('1. enumeration minus Pfaffian formulas, N = 4..7', e, e < 1e-12)

# 2. Comparison lemma: random covariances on three sites, random f, and h with 2 sum h_l rho_l(f) <= h_0
def moments(C, f, M):
    Z = 0.0; S = np.zeros((3, 3)); K = len(f)-1
    for a in range(-M, M+1):
        for b in range(-M, M+1):
            c = -a-b
            if max(abs(a), abs(b), abs(c)) > K: continue
            q = np.array((a, b, c), float); W = f[abs(a)]*f[abs(b)]*f[abs(c)]*math.exp(-.5*q@C@q)
            Z += W; u = C@q; S += W*np.outer(u, u)
    return C-S/Z
low = 9.9; most = 0
B = np.array([[1, -1, 0], [1, 1, -2]])/np.sqrt([[2], [6]])         # neutral vectors
for trial in range(40):
    X = rng.normal(size=(3, 3)); C = X@X.T+.2*np.eye(3)
    m = np.arange(0, 40); lg = -rng.uniform(.05, .5)*m*m-rng.uniform(0, 1.5)*(m % 2 == 1); g = np.exp(lg); lf = np.concatenate((lg[:0:-1], lg))
    rho = [math.exp(max(lf[c]-(lf[c-l]+lf[c+l])/2 for c in range(l, 79-l))) for l in range(1, 6)]; most = max(most, max(rho))
    x = rng.uniform(0, 1, 5); x /= 2*np.dot(x, rho); h = np.concatenate(([1.], x))
    if CONTROL: h = np.exp(-.02*np.arange(12)**2); g = np.array([1, .05, 1e-6, 1e-9])   # f much weaker than h
    d = B@(moments(C, h, 12)-moments(C, g[:13], 12))@B.T
    low = min(low, np.linalg.eigvalsh(d)[0])
report('2. comparison lemma: lowest eigenvalue, 40 random cases', low, low > -1e-12 and most < 1e6)

# 3. Discrete time: duality at infinite potential, and the bound alpha/2 for alpha <= 1
def bessel(m, x): return sum((x/2)**(2*j+m)/(math.factorial(j)*math.factorial(j+m)) for j in range(30))
def share(N, al, lam, Q):
    k = 2*np.pi*np.arange(N)/N; Ck = np.zeros(N); Ck[1:] = np.pi/(al*np.sin(k[1:]/2))
    C = np.array([[np.sum(Ck*np.cos(k*(i-j)))/N for j in range(N)] for i in range(N)])
    w = np.ones(Q*N+1) if lam is None else np.array([bessel(m, lam) for m in range(Q*N+1)]); Z = 0; S = np.zeros(N)
    for q in itertools.product(range(-Q, Q+1), repeat=N-1):
        q = np.array(q+(-sum(q),)); W = math.exp(-q@C@q/2)*np.prod(w[np.abs(q)]); Z += W; S += W*np.abs(np.fft.fft(q))**2/N
    return (1-Ck*S/Z)[1:N//2+1]
a = 1.4; e = max(np.abs(share(N, a, None, Q)+share(N, a if CONTROL else 1/a, None, Q)-1).max() for N, Q in ((4, 6), (5, 4)))
report('3. duality r(alpha)+r(1/alpha)-1 at alpha = 1.4, N = 4, 5', e, e < 1e-7)
if not CONTROL:
    e = min((share(4, al, l, 5)-al/2).min() for al in (.6, .9, 1.) for l in (.3, 2., 8., None))
    report('4. smallest r - alpha/2 for alpha = 0.6, 0.9, 1 and four potentials', e, e > -1e-9)
print('largest memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3)))
print('RESULT', 'PASS' if bad == 0 else 'FAIL'); sys.exit(bad != 0)
