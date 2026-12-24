"""Test program 1 (floating point): expansion in modes, discrete ordinates.
Side i: (u_i+m) df/dx = K_i f - f. The nodes t are cosines in the frame of the shock, t = 0 is a panel end; m = (t-u)/(1-u t).
Prints lines "key r u1 value ..." that check_paper.py reads."""
import numpy as np
from numpy.polynomial.legendre import leggauss, legvander
from scipy.optimize import brentq

def nodes(n):
    y, w = leggauss(n); y = (y + 1) / 2; w = w / 2
    t, wt = y * y, 2 * y * w
    return np.concatenate([-t[::-1], t]), np.concatenate([wt[::-1], wt])

def matrix(u, T, W, law):
    """law: Legendre eigenvalues k_0 = 1, k_1, ... of a rotation-invariant kernel, or a function sigma(m, m')"""
    m = (T - u) / (1 - u * T); wm = W * (1 - u * u) / (1 - u * T) ** 2 / 2
    if callable(law): K = law(m[:, None], m[None, :]) * wm[None, :]
    else:
        L = len(law) - 1; Q = legvander(m, L); K = (Q * ((2 * np.arange(L + 1) + 1) * np.array(law))) @ (Q * wm[:, None]).T
    return m, wm, K

def exits(u, T, W, law, side, absorb=0.0):
    """matrix that maps the incoming to the outgoing density at the shock; absorb = lambda Gamma/nu"""
    m, wm, K = matrix(u, T, W, law); n = len(m) // 2
    l, V = np.linalg.eig((K - np.eye(2 * n) - absorb * np.diag(1 + u * m)) / (u + m)[:, None])
    assert abs(l.imag).max() < 1e-7 * abs(l).max(); l = l.real; V = V.real
    if absorb == 0.0: l[np.argmin(abs(l))] = -1e-300          # the constant: allowed on side 2, forbidden on side 1
    A = V[:, l > 0] if side == 1 else V[:, l < 0]; assert A.shape[1] == n
    up = T < 0
    return m, wm, (A[~up] @ np.linalg.inv(A[up]) if side == 1 else A[up] @ np.linalg.inv(A[~up]))

def cycle(u1, u2, law1, law2, n=26, a1=0.0, a2=0.0):
    T, W = nodes(n); m, wm, R1 = exits(u1, T, W, law1, 1, a1); _, _, R2 = exits(u2, T, W, law2, 2, a2); up = T < 0
    w = (u1 - u2) / (1 - u1 * u2); D = (1 + w * m) / np.sqrt(1 - w * w)
    def Lam(s, vector=False):
        e, V = np.linalg.eig((D[up] ** -s)[:, None] * (R2 @ ((D[~up] ** s)[:, None] * R1))); i = np.argmax(e.real)
        return (e[i].real, V[:, i].real) if vector else e[i].real
    return Lam, m, wm, up, D, R1

def index(u1, u2, law1, law2, n=26, a1=0.0, a2=0.0):
    Lam = cycle(u1, u2, law1, law2, n, a1, a2)[0]; s0 = 3 * u1 / (u1 - u2)
    return brentq(lambda s: Lam(s) - 1, s0 * .8, s0 * 1.3, xtol=1e-13)

def equation30(u1, u2):             # Kirk and Schneider 1987, eq. (30)
    x, g = leggauss(60); w = (u1 - u2) / (1 - u1 * u2)
    return brentq(lambda s: np.sum(g * (1 + w * x) ** -s * (u1 + x)), 3.0, 9.0, xtol=1e-14)

ISO = [1.0]
def hg(g): return [g ** l for l in range(40)]                 # Henyey-Greenstein
def diffusion(L=20): return [1 - l * (l + 1) / (L * (L + 1)) for l in range(L + 1)]      # small-angle limit, lambda_l ~ l(l+1)
LAWS = (("hg.5/hg.5", hg(.5), hg(.5)), ("iso/hg.5", ISO, hg(.5)), ("mix/hg-.3", [1, -.2, .1], hg(-.3)))

if __name__ == "__main__":
    for r in (4., 3., 2.):
        for u1 in (.3, .1, .03, .01):
            u2 = u1 / r; s0 = 3 * r / (r - 1); s = index(u1, u2, ISO, ISO); k = equation30(u1, u2); kw = (3 * u1 - 2 * u1 * u2 ** 2 + u2 ** 3) / (u1 - u2)
            print(f"iso {r:.0f} {u1} {s:.10f} {(s-s0)/u1**2:.5f}"); print(f"eq30 {r:.0f} {u1} {k:.10f} {(k-s0)/u1**2:.5f}"); print(f"kw {r:.0f} {u1} {kw:.10f} {(kw-s0)/u1**2:.5f}")
    k = equation30(.5, .125); print(f"eq30 4 0.5 {k:.10f} {(k-4)/.25:.5f}"); print(f"fast 4 0.5 {index(.5,.125,ISO,ISO):.7f}"); print(f"fast 3 0.9 {index(.9,.3,ISO,ISO):.7f}"); print(f"fastdiffusion 4 0.5 {index(.5,.125,diffusion(),diffusion()):.5f}")
    for name, a, b in LAWS:
        for r in (4., 2.):
            s = index(.03, .03 / r, a, b); print(f"law:{name} {r:.0f} 0.03 {s:.10f} {(s-3*r/(r-1))/.03**2:.4f}")
    for r in (4., 3.):
        for u1 in (.3, .1, .03): s = index(u1, u1 / r, diffusion(), diffusion()); print(f"diffusion {r:.0f} {u1} {s:.8f} {(s-3*r/(r-1))/u1**2:.4f}")
    # a symmetric law that is not rotation invariant: linear term
    P3 = lambda x: (5 * x ** 3 - 3 * x) / 2; law = lambda a, b: 1 + .4 * (a * P3(b) + P3(a) * b)
    for u1 in (.03, .01, .003): print(f"notinvariant 4 {u1} {(index(u1, u1/4, law, law)-4)/u1:.5f}")
    # the quantities of the proof of Theorem 2.3 against their bounds, at the exact root and off the root
    inv = lambda u: brentq(lambda k: 1 / np.tanh(k) - 1 / k - u, 1.5 * u, 6 * u, xtol=1e-15, rtol=1e-15); worst = [0.] * 4
    for u1 in (.01, .005):
        for th in (.1, .25, .5, .75, .9):
            u2 = th * u1; Lam, m, wm, up, D, R1 = cycle(u1, u2, ISO, ISO, 28); w = (u1 - u2) / (1 - u1 * u2); k1, k2 = inv(u1), inv(u2)
            for h in (None, -1., 1.):
                s = index(u1, u2, ISO, ISO, 28) if h is None else 3 + 3 * th * u1 * (1 + h * u1 ** 2) / w
                L, g = Lam(s, True); g = g / g[0]; full = np.zeros(len(m)); full[up] = g; full[~up] = R1 @ g
                psi1 = 1 / (1 + k1 * (u1 + m)); phi = full / psi1; X = phi[up].max() / phi[up].min() - 1; j = np.log(D ** s * psi1); osc = max(np.ptp(j[up]), np.ptp(j[~up]))
                Y = D ** (s - 3) / (1 + k2 * (u2 + (m + w) / (1 + w * m))) - 1; e = u1
                E1 = np.sum(wm * (u1 + m) * Y * full) - (1 + X / 2) * phi.min() * np.sum(wm * (u1 + m) * psi1 * (1 + Y))
                for i, v in enumerate((osc / e ** 2 / (3.3 + 1.6 * th), X / e ** 2 / (21.7 + 10.5 * th), np.ptp(Y) / (th * e ** 2) / (1.85 + 3.2 * th), abs(E1) / phi.min() / (th * e ** 4) / 20.2142)): worst[i] = max(worst[i], v)
    print("bounds 0 0 largest quotient quantity/bound for osc log(1+j), X, osc Y, E1: %.3f %.3f %.3f %.4f" % tuple(worst))
    # time scale: s'(0) for constant scattering rates nu1, nu2
    for r, n1, n2 in ((4., 1., 1.), (4., 5., 1.), (3., 1., 5.)):
        for u1 in (.3, .1, .03):
            u2 = u1 / r; d = 3e-3 * u2 * u2 * min(n1, n2); G1, G2 = (1 - u1 * u1) ** -.5, (1 - u2 * u2) ** -.5
            F = lambda lam: index(u1, u2, ISO, ISO, 24, lam * G1 / n1, lam * G2 / n2); t = (-5 * F(d) + 8 * F(2 * d) - 3 * F(3 * d)) / (2 * d); t0 = 3 / (u1 - u2) * (1 / (3 * n1 * u1) + 1 / (3 * n2 * u2))
            print(f"time:{n1:.0f},{n2:.0f} {r:.0f} {u1} {t:.6g} {(t/t0-1)/u1**2:.3f}")
    print("RESULT program_one done")
