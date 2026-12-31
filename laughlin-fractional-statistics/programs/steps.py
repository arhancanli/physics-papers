"""usage: steps.py . Single steps of the proofs, tested at m = 1 (beta = 2), where radial problems and pairs of holes are exactly solvable. Floating point; it proves nothing.
1 the change of background; 2 free energy when a ring charge is moved outwards; 3 a far step; 4 a near step with its constant; 5 Berry phases from products of overlaps."""
import sys, resource, numpy as np
bad = 0
def rep(ok, text, control=False):
    global bad
    if control: print("CONTROL %s: %s" % (text, "refused" if not ok else "ACCEPTED")); bad += bool(ok)
    else: print("%s %s" % ("ok  " if ok else "FAIL", text)); bad += not ok
# ---- radial backgrounds: density 1/pi on a disc of mass N+1, minus a ring of mass 1 at scale L
N = 800; A = np.sqrt(N+1.0); M = 12000; h = A/M; r = (np.arange(M)+.5)*h; area = 2*np.pi*r*h; lr = np.log(r); J = np.arange(N)[:, None]
def ring(L):
    x = r/L; s = np.where((x > .5) & (x < 1), np.exp(-.05/np.clip((x-.5)*(1-x), 1e-9, None)), 0.0); return s/(s*area).sum()
def pot(mu):                      # log * mu for a radial mu
    d = mu*area; c = np.cumsum(d); t = np.cumsum((lr*d)[::-1])[::-1]; return (c-d/2)*lr+t-lr*d/2
def lognorms(U, w):               # log of int |z|^(2j) exp(-2U) w, j = 0..N-1
    out = np.empty(N); b = -2*U+np.log(w)+np.log(area)
    for j in range(N): e = 2*j*lr+b; m = e.max(); out[j] = m+np.log(np.exp(e-m).sum())
    return out
class B:
    def __init__(s, L):
        s.mu = 1/np.pi-ring(L); assert s.mu.min() > 0; s.U = pot(s.mu); s.h = lognorms(s.U, s.mu); s.logK = (s.U*s.mu*area).sum()+s.h.sum()
b = {L: B(L) for L in (4, 6, 8, 12, 16, 24)}
# 1
m1, m2 = b[6], b[12]; d = m2.mu-m1.mu; Ld = pot(d); lhs = lognorms(m1.U+Ld, m1.mu).sum()-m1.h.sum()
quad = (Ld*d*area).sum(); lin = (Ld*m1.mu*area).sum(); rest = m2.logK-m1.logK+lognorms(m2.U, m1.mu).sum()-m2.h.sum()
rhs = -2*lin-quad+rest; print("change of background: left %.7f right %.7f" % (lhs, rhs))
rep(abs(lhs-rhs) < 1e-6, "change of background"); rep(abs(lhs-(-2*lin+quad+rest)) < 1e-6, "change of background with the other sign of the quadratic term", True)
# 2
v = [b[2*L].logK-b[L].logK for L in (4, 6, 8, 12)]; print("log K(ring 2L) - log K(ring L), L = 4, 6, 8, 12:", " ".join("%.4f" % x for x in v))
rep(all(abs(v[i+1]) < abs(v[i]) for i in range(3)) and abs(v[3]) < .004, "the free energy forgets the scale of a ring")
nn = b[24].h.sum()-b[12].h.sum(); print("the same without the neutral energy of the background: %.4f" % nn); rep(abs(nn) < .004, "a charge that is moved without its neutral energy", True)
# 3, 4 : X = exp(2 sum u_R)
def uR(R): u = lr-pot(ring(R)); u[r >= R] = 0; return u
def EX(R, L): return (lognorms(b[L].U-uR(R), b[L].mu)-b[L].h).sum()
x = [EX(6, L) for L in (12, 24)]; print("log E[X] for R = 6 with the ring at 12, 24: %.6f %.6f" % tuple(x)); rep(abs(x[0]-x[1]) < 1e-3, "far step")
near = []
for R in (4, 6, 8, 12):
    k1 = 2*(uR(R)*(b[2*R].mu-b[R].mu)*area).sum(); near.append(EX(R, 2*R)-EX(R, R)-k1)
print("near step, true value minus kappa_1, R = 4, 6, 8, 12:", " ".join("%.4f" % x for x in near), " kappa_1 = %.4f" % k1)
rep(all(near[i+1] < near[i] for i in range(3)) and abs(near[3]) < .008, "near step with the constant kappa_1"); rep(abs(near[3]+k1) < .008, "near step without the constant", True)
# ---- 5: m = 1, N particles, holes at a and b: overlaps from the kernel K(x,y) = sum_{l<=N+1} (x conj y)^l / l!
def ker(x, y, n):
    t = np.ones_like(x*np.conj(y)); s = t.copy()
    for l in range(1, n+1): t = t*x*np.conj(y)/l; s = s+t
    return s
def overlap(a, a2, b0, n):        # int prod conj(z-a) (z-a2) |z-b0|^2 ..., up to a constant
    if b0 is None: return ker(a2, a, n)
    return (ker(a2, a, n+1)*ker(b0, b0, n+1)-ker(a2, b0, n+1)*ker(b0, a, n+1))/((np.conj(a)-np.conj(b0))*(a2-b0))
def berry(path, b0, n):
    nx = np.roll(path, -1); return -np.angle(overlap(path, nx, b0, n)).sum()
t = 2*np.pi*np.arange(4000)/4000; n = 60; b0 = .3+.2j
for R in (1.0, 2.0, 3.0):
    c = b0+R*np.exp(1j*t); th = berry(c, b0, n)-berry(c, None, n); ex = 2*np.pi*(1-R*R/np.expm1(R*R)); print("circle r = %.1f: statistics phase / 2 pi = %.6f, formula %.6f" % (R, th/2/np.pi, ex/2/np.pi)); rep(abs(th-ex) < 2e-3, "circle r = %.1f" % R)
el = 2.2*np.cos(t)+1.1j*np.sin(t); ph = berry(el, None, n); print("ellipse without second hole: phase %.5f, -2 Area/m = %.5f" % (ph, -2*np.pi*2.2*1.1)); rep(abs(ph+2*np.pi*2.42) < 1e-3, "area term")
rep(abs(berry(el[::-1], None, n)+2*np.pi*2.42) < 1e-3, "area term for the reversed path with the same sign", True)
th = berry(1.5*np.exp(1j*t), 5+0j, n)-berry(1.5*np.exp(1j*t), None, n); print("circle that does not enclose the second hole: phase / 2 pi = %.6f" % (th/2/np.pi)); rep(abs(th) < 1e-2, "winding number zero")
u = np.linspace(2, 4, 4001); f = 2*np.pi*(1-u*u/np.expm1(u*u)); av = (((f[1:]/u[1:]+f[:-1]/u[:-1])/2)*np.diff(u)).sum()/np.log(2); g = lambda x: -np.expm1(-x*x)/x**2
rep(abs(av+np.pi*np.log(g(4.)/g(2.))/np.log(2)) < 1e-6, "average over the size of the loop = increment of log g")
mb = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10); print("peak memory %.0f MB" % mb); print("RESULT ok" if not bad else "RESULT FAILED %d" % bad); sys.exit(int(bad > 0))
