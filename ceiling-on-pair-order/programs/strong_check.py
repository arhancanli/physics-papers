"""Program 2 for Theorem 3 (floating point, own formulae): the smallest T with condition (C), from exponentials of the 4x4 and 2x2 matrices of one site;
sup over U of U min(ceiling, T_+(U))/t^2 must stay below 160, 104, 58, 38."""
import numpy as np
from itertools import product
from scipy.linalg import expm
A = np.array([[0, 1, 1, 0], [1, 0, 0, 1], [1, 0, 0, 1], [0, 1, 1, 0.]])
def Q(a, u):
    K = expm(np.diag([0, -u, -u, 0.])+a*A); P = expm(np.array([[0, 2*a], [2*a, -u]])); return K[0, 1]+K[2, 3], .5*(np.trace(P)-1-np.exp(-u))
def cond(k, U, T, g):
    u = U/T/2; th = g*Q(k/T, u)[0]
    if th >= 1: return 9.
    s = [abs(sum(x)) for x in product((1, -1), repeat=k)]; v = {l: Q(l/T, u)[1] for l in set(s)}
    return g*(th*v[k]+(1-th)*np.mean([v[l] for l in s]))
def Tplus(k, U, g):
    lo, hi = 2./U, 60.                                       # (C) is monotone in T
    for _ in range(40):
        m = np.sqrt(lo*hi); lo, hi = (lo, m) if cond(k, U, m, g) < 1 else (m, hi)
    return hi
if __name__ == "__main__":
    ok = True
    for d, g, C in ((3, 1., 160), (3, .5, 104), (2, 1., 58), (2, .5, 38)):
        cap = {3: 3.9, 2: 2.34}[d]; Us = np.r_[np.arange(10, 90, .5), 100, 200, 500, 1000]; v = [min(cap, Tplus(2*d-1, U, g))*U for U in Us]
        i = int(np.argmax(v)); ok &= v[i] < C
        print("d", d, "g", g, "largest U min(ceiling, T_+): %.2f at U = %.1f t, claimed %d; T_+ U at 100, 200, 500, 1000:" % (v[i], Us[i], C), [round(x, 1) for x in v[-4:]], flush=True)
    print("RESULT strong_check:", "PASSED" if ok else "FAILED")
