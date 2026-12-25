"""Tests (floating point, mpmath) of single formulas of the paper.  A test can refute a formula and does not prove it.
 1  the shifted contour for the amplitude C_11 (equation for kappa in Section 4), Gaussian F, d = 1
 2  Section 6, kinematics: |arg w'|, |arg m'| <= pi/12, |Im theta'| < pi/2, d Re theta'/dp_1 >= 0.8/w at random points
 3  the bound (2 nu)^j for the derivatives of the cut-off function (nu = 3, from its exact Fourier transform)
 4  the correction of the symplectic basis: Q s^ Q^T = s for Q = (s s^^-1)^(1/2)
 5  |g(theta-i) g(theta+i pi-i)| and the exponent 1 - pi in Proposition 6.3
With the argument 'control' the constant 0.8 is replaced by the wrong constant 0.99 and test 2 must fail (exit code 1)."""
import sys, random
from mpmath import mp, mpf, mpc, pi, exp, sinh, cosh, sqrt, quad, arg, log, linspace, inf, conj, matrix, sqrtm, norm, sin, cos, fabs
mp.dps = 25; random.seed(12); bad = []; const = mpf('0.99') if 'control' in sys.argv else mpf('0.8')
def report(name, ok, info=''):
    print(('ok    ' if ok else 'FAILED')+' '+name+' '+info, flush=True)
    if not ok: bad.append(name)
# 1
mu = mpf(2); g = lambda z: (mu/pi)**0.25*exp(-mu*z*z/2)
for x in (mpf('0.3'), mpf(2)):
    a = quad(lambda t: exp(1j*x*sinh(t))*g(t)*conj(g(t+1j*pi)), linspace(-6, 6, 25)); b = quad(lambda t: exp(-x*cosh(t))*abs(g(t+1j*pi/2))**2, linspace(-6, 6, 25))
    report('1 contour shift, m r = '+mp.nstr(x, 3), abs(a-b) < 1e-12*abs(b), 'difference '+mp.nstr(abs(a-b), 2))
# 2
lo, ang, im = inf, 0, 0
for _ in range(20000):
    d = 3; scale = 10**random.uniform(-2, 2); p = [random.gauss(0, 1)*scale for _ in range(d)]; q = [random.gauss(0, 1) for _ in range(d)]
    n = sum(c*c for c in q)**.5; f = 0.5*random.random()**0.1/n; q = [c*f for c in q]                     # mu = 1, |q| < 1/2
    if random.random() < .3: q = [abs(f*n)*c/sum(t*t for t in p)**.5 for c in p]                            # q parallel to p
    pc = [complex(a, -b) for a, b in zip(p, q)]; w = (1+sum(a*a for a in p))**.5; wc = (1+sum(c*c for c in pc))**.5; mc = (1+sum(c*c for c in pc[1:]))**.5
    import cmath
    ang = max(ang, abs(cmath.phase(wc)), abs(cmath.phase(mc))); th = cmath.log((pc[0]+wc)/mc); im = max(im, abs(th.imag)); lo = min(lo, (1/wc).real*w)
report('2 arguments of w and m', ang <= float(pi)/12+1e-12, f'largest {ang:.4f}, pi/12 = {float(pi)/12:.4f}')
report('2 |Im theta| < pi/2', im < float(pi)/2, f'largest {im:.4f}'); report(f'2 derivative >= {mp.nstr(const, 2)}/w', lo >= const, f'smallest {lo:.4f}')
# 3
nu = 3; hat = lambda k: 9*(sin(4.5*k)/(4.5*k) if k else 1)*((sin(k/(2*nu))/(k/(2*nu))) if k else 1)**nu
for j in range(0, 2):
    v = max(abs(quad(lambda k: hat(k)*k**j*(cos(k*t) if j == 0 else sin(k*t)), linspace(0, 400, 161), maxdegree=4)/pi) for t in (0, 4, 4.25, 4.5, 4.75))
    report(f'3 derivative {j} of the cut-off function', v <= (2*nu)**j*mpf('1.001'), f'largest {mp.nstr(v, 4)}, bound {(2*nu)**j}')
# 4
s = matrix([[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]); e = matrix(4, 4)
for i in range(4):
    for j in range(i): e[i, j] = mpf(random.uniform(-.02, .02)); e[j, i] = -e[i, j]
h = s+e; Q = sqrtm(s*h**-1); report('4 corrected symplectic basis', norm(Q*h*Q.T-s) < 1e-15, 'error '+mp.nstr(norm(Q*h*Q.T-s), 2))
# 5
t = mpf('0.7'); r = abs(g(t-1j)*g(t+1j*pi-1j))/(g(t)**2*exp(mu*(1+(pi-1)**2)/2)); report('5 modulus on the line Im = -1', fabs(r-1) < 1e-18); report('5 exponent', fabs((1+(pi-1)**2)/2-pi**2/2-(1-pi)) < 1e-20)
sys.exit(1 if bad else 0)
