# Numerical check of the reduction (no rigour): do the scaling functions solve the time-dependent equations of the model?
# Fields in physical variables are built from the ansatz with arbitrary constants; the time derivative at fixed enclosed
# mass is taken by finite differences.  Profile: Runge-Kutta integration of the equations for (m, R u^2, u, l).
# Two wrong versions (heat flux reversed; exponent g wrong by 5 percent) must give a large residual.
import numpy as np
from scipy.interpolate import CubicSpline


def profile(n, al, c, xm=12.0, N=24000):
    def F(x, y):
        m, P, u, l = y
        R = P / u**2
        D = l / (x * x * R * u**n)
        bracket = (6 - al) / 2 - (3 - al) * m / (x * x * R) * (-3 * D / u - (-m / (x * u) ** 2 + 2 * D / u))
        return np.array([x * x * R, -m * R / x**2, -D, c * x * x * R * u * u * bracket])

    h = xm / N
    x = h
    y = np.array([h**3 / 3, 1 - h * h / 6, 1 - c * (6 - al) / 12 * h * h, c * (6 - al) / 6 * h**3])
    X, Y = [x], [y]
    for i in range(N - 1):
        k1 = F(x, y)
        k2 = F(x + h / 2, y + h / 2 * k1)
        k3 = F(x + h / 2, y + h / 2 * k2)
        k4 = F(x + h, y + h * k3)
        y = y + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        x += h
        X.append(x)
        Y.append(y)
    X, Y = np.array(X), np.array(Y)
    return X, Y[:, 0], Y[:, 1] / Y[:, 2] ** 2, Y[:, 2]


def test(n, al, c, G=1.7, kap=0.83, rho0=2.3, r0=0.61, sgn=1.0, gfac=1.0):
    X, m, R, u = profile(n, al, c)
    sm, sR, su = [CubicSpline(X, q) for q in (m, R, u)]
    M0 = 4 * np.pi * rho0 * r0**3
    v0 = np.sqrt(4 * np.pi * G * rho0 * r0**2)
    g = (2 + (1 - n) * (2 - al) / 2) * gfac
    tc = 4 * np.pi * r0**2 * v0 ** (1 - n) / (g * c * kap)
    lam = lambda t: (1 - t / tc) ** (1 / g)
    rho = lambda r, t: rho0 * lam(t) ** (-al) * sR(r / (r0 * lam(t)))
    v = lambda r, t: v0 * lam(t) ** ((2 - al) / 2) * su(r / (r0 * lam(t)))
    M = lambda r, t: M0 * lam(t) ** (3 - al) * sm(r / (r0 * lam(t)))
    t = 0.37 * tc
    r = r0 * lam(t) * np.array([0.5, 1.0, 2.0, 4.0, 8.0])
    dr, dt = 1e-3 * r, 1e-4 * tc
    d = lambda f: (f(r - 2 * dr) - 8 * f(r - dr) + 8 * f(r + dr) - f(r + 2 * dr)) / (12 * dr)
    mass = d(lambda q: M(q, t)) / (4 * np.pi * r * r * rho(r, t)) - 1
    hydro = d(lambda q: rho(q, t) * v(q, t) ** 2) / (-G * M(r, t) * rho(r, t) / r**2) - 1

    def L(q):
        h = 1e-3 * q
        dv = (v(q - 2 * h, t) - 8 * v(q - h, t) + 8 * v(q + h, t) - v(q + 2 * h, t)) / (12 * h)
        return -sgn * kap * q**2 * rho(q, t) * v(q, t) ** n * dv

    def entropy(tt):  # ln(v^3/rho) at the radius that encloses at time tt the mass M(r,t)
        q = r.copy()
        for _ in range(30):
            q = q - (M(q, tt) - M(r, t)) / (4 * np.pi * q * q * rho(q, tt))
        return np.log(v(q, tt) ** 3 / rho(q, tt))

    Dt = (entropy(t + dt) - entropy(t - dt)) / (2 * dt)
    energy = d(L) / (-4 * np.pi * r * r * rho(r, t) * v(r, t) ** 2 * Dt) - 1
    return np.abs(mass).max(), np.abs(hydro).max(), np.abs(energy).max(), L(r).min() > 0


ok = True
for n, al, c in ((0, 2.206376490593677, 6.1462831165607e-4), (4, 2.188926423078376, 5.0176141543517e-4)):
    a = test(n, al, c)
    b1, b2 = test(n, al, c, sgn=-1.0)[2], test(n, al, c, gfac=1.05)[2]
    ok = ok and max(a[:3]) < 1e-5 and a[3] and b1 > 1 and b2 > 1e-2
    print('n=%d relative residuals below 1e-5: mass %s, hydrostatic %s, energy %s; L>0 %s' % ((n,) + tuple(bool(q < 1e-5) for q in a[:3]) + (bool(a[3]),)))
    print('    wrong versions: heat flux reversed, residual %.2f; g wrong by 5 percent, residual %.3f' % (b1, b2))
print('RESULT model_check ok=%s' % bool(ok))
