"""One orbital per site with one phonon mode (Remark 10.5): Delta from the formula with coherent states and from a
truncated matrix. It is above 1 at every coupling. Floating point; used in no proof."""
import sys
import numpy as np
from scipy.integrate import quad


def formula(g, u):                                        # units omega = 1, e = E(1)-E(0) = g^2 - U/2 > 0
    a, e = g*g, g*g*(1-u/2)
    f = lambda sign: quad(lambda s: np.exp(-2*e*s-2*a*(1+sign*np.exp(-s))), 0, np.inf, limit=400, epsabs=1e-13)[0]
    return f(-1)/f(1)


def matrix(g, u, n=60):
    b = np.diag(np.sqrt(np.arange(1, n+1)), 1)
    k = {q: b.T@b+g*q*(b+b.T)+u*g*g/2*q*q*np.eye(n+1) for q in (-1, 0, 1)}      # q = electrons - 1
    (e0, vm), (_, vp), (e, v) = (np.linalg.eigh(k[q]) for q in (-1, 1, 0))
    fm, fp = vm[:, 0], vp[:, 0]
    x, sm, sp_ = e-e0[0], v.T@fm, v.T@fp
    d = 1/np.add.outer(x, x)
    rho, z = sm*sp_, .5*sm**2
    return 4*4*(z@d@z)/(4*(rho@d@rho))


bad = 0
for g, u in ((.1, 0), (.3, 0), (.3, 1), (1., 0), (1., 1.5)):
    a, b = formula(g, u), matrix(g, u)
    bad += abs(a/b-1) > 1e-6 or a <= 1
    print(f'g/omega={g} U={u}G  Delta={a:.5f} (formula) {b:.5f} (matrix)')
print(f'RESULT one_orbital: Delta>1 in all cases, two computations agree; failures {bad}')
sys.exit(int(bad))
