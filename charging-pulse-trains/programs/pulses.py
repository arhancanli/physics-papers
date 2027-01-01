"""Checks of the theorems by routes that do not use the closed optimum: matrices of the circuit in the time domain, any shape, reversals allowed.
Units of the one-element part: relaxation time 1, resistance 1, total charge 1. Floating point. This does not verify the proofs."""
import numpy as np, resource
bad = 0
def ok(name, good, *v):
    global bad; bad += not good; print("ok " if good else "BROKEN", name, *["%.7g" % z for z in v])
L = lambda t: 1/np.tanh(t)-1/t
def cc(x): return (x+np.expm1(-x))/x**2 if x > .02 else .5-x/6+x*x/24-x**3/120          # constant current, duration x
def saving(N, x): u = -np.expm1(-x); l = L(x/2/N); return u*u*l/((x-u)*(2*N-u*l))         # Theorem 2, best shape
def form(n, T, parts, R0=0., late=True):                                                  # heat of n equal cells of charge 1/n each, as a matrix
    h = T/n; k = np.abs(np.subtract.outer(np.arange(n), np.arange(n))); H = R0/h*np.eye(n)
    for R, tau in parts:
        g = h/tau; M = (2*np.sinh(g/2)/g)**2*np.exp(-k*g)/2; np.fill_diagonal(M, cc(g)); H += R/tau*M
        if not late: a = (-np.expm1(-g)/g)*np.exp(-np.arange(n)[::-1]*g); H -= R/tau/2*np.outer(a, a)   # leave out what is released after the end
    return H
def best(N, m, T, parts, R0=0.):                                                          # best repeated period of m cells, and constant current
    H = form(N*m, T, parts, R0).reshape(N, m, N, m).sum(axis=(0, 2))/N**2
    y = np.linalg.solve(H, np.ones(m)); return 1/y.sum(), H.sum()/m**2, y/y.sum()
def pulse(N, x, d):                                                                       # equal on-off pulses, time domain
    p = x/N; a = d*p; j = np.arange(1, N); return (N*cc(a)+np.sum((N-j)*np.exp(-j*p))*(2*np.sinh(a/2)/a)**2)/N**2
def extra(N, x, d):                                                                       # Theorem 3, frequency domain
    y = x/N; n = np.arange(1, 200001)
    return (2*np.sum(np.sinc(n*d)**2/(1+(2*np.pi*n/y)**2))-np.expm1(-x)/x*(1-(np.sinh(d*y/2)/d/np.sinh(y/2))**2))/x
for N, x, m in [(1, 2.688, 200), (2, 2.522, 120), (3, 2.499, 100), (10, 2.482, 40), (30, 2.481, 14)]:
    v = []
    for q in (m//2, m): b, c, _ = best(N, q, x, [(1., 1.)]); v.append(N*N*(1-b/c))
    w = 2*v[1]-v[0]; f = N*N*saving(N, x)
    ok("N=%d: N^2 x saving of the best shape on two grids, extrapolated, Theorem 2" % N, v[0] < v[1] < f and abs(w-f) < .04*f, v[0], v[1], w, f)
xs = np.exp(np.linspace(np.log(.02), np.log(250), 20001)); last = 1; good = True
for N in (1, 2, 3, 5, 10, 30, 100):
    s = np.array([saving(N, x) for x in xs]); k = s.argmax(); good &= N*N*s[k] < last and N*N*s[k] <= .12231; last = N*N*s[k]
    print("MAX N %d saving_percent %.5f at T/tau %.3f N2s %.6f" % (N, 100*s[k], xs[k], last))
ok("N^2 x largest saving falls with N and stays below 0.12231", good, last)
rng = np.random.default_rng(11); w = f = 0
for t in range(200):
    N = int(rng.integers(1, 6)); T = 10**rng.uniform(-1, 1); R0 = rng.choice([0, .1]); parts = [(rng.exponential(), 10**rng.uniform(-2, 2)) for _ in range(rng.integers(1, 5))]
    b, c, _ = best(N, 40, T, parts, R0); w = max(w, N*N*(1-b/c)); f = max(f, (R0+sum(R/(1+2*s/T) for R, s in parts))/T/b)
ok("200 random circuits: N^2 x saving below 0.12231, heat above the floor of Theorem 1", w < .12231 and f <= 1+1e-9, w, f)
e = max(abs(extra(N, x, d)/(pulse(N, x, d)-cc(x))-1) for N in (1, 2, 7) for x in (.5, 3, 20) for d in (.1, .5, .8))
ok("on-off pulses: frequency formula of Theorem 3 against the time domain", e < 1e-7, e)
low = min(pulse(N, x, d)/cc(x) for N in (1, 2, 3, 7, 30) for x in np.exp(np.linspace(-4, 5, 40)) for d in np.linspace(.02, .98, 25))
ok("on-off pulses: heat ratio minus 1 is positive on a grid of 5000 cases, smallest value", low > 1, low-1)
w = 9
for t in range(200):                                                                      # Corollary with the form factor, random shapes with reversals
    N = int(rng.integers(1, 6)); T = 10**rng.uniform(-1, 1); R0 = rng.uniform(.02, 1); parts = [(rng.exponential(), 10**rng.uniform(-1, 1)) for _ in range(2)]
    q = rng.normal(1, rng.uniform(.1, 2), 20); q /= q.sum(); H = form(20*N, T, parts, R0); I = np.tile(q, N)/N; c = H.sum()/(20*N)**2
    F2 = 20*np.sum(q*q); rc = c*T; w = min(w, I@H@I/c-(1+(F2-1)*R0/rc-.12231/N**2*(1-R0/rc)))
ok("200 random shapes with reversals: heat above the bound with the form factor, smallest margin", w > 0, w)
r = pulse(2, 1.9, .05/.95)/cc(1.)
ok("last rest left out of the time: two pulses in the first and last 5 per cent, no series resistance", abs(r-.9313) < 1e-3, r)
n = 300; t = (np.arange(n)+.5)/n*2; h = 2/n                                              # a ringing kernel is not a mixture of decaying exponentials
k = np.abs(np.subtract.outer(t, t)); H = .5*np.exp(-.3*k)*np.cos(2*k)+.02*np.eye(n)/h; y = np.linalg.solve(H, np.ones(n)); v = H.sum()/n**2*y.sum()
ok("a ringing response breaks the factor 1.13936 (must fail)", v > 1.13936, v)
q = np.zeros(200); q[-4:] = .25; A, B = form(200, 5., [(1., 1.)], 0, False), form(200, 5., [(1., 1.)]); u = np.full(200, .005)
ok("heat counted only while charging breaks it (must fail); total of the same program is larger", u@A@u/(q@A@q) > 1.13936 and q@B@q > u@B@u, u@A@u/(q@A@q), q@B@q/(u@B@u))
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; print("peak MB %.0f" % (m if m > 1 else m*1e3))
print("RESULT ALL PASSED" if not bad else "RESULT BROKEN")
