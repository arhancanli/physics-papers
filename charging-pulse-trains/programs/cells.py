"""Three cells with printed parameters (milliohm, seconds). Warburg term Aw/sqrt(j w) as a sum of elements. Usage: cells.py [value of R0 of cell B]
Rc(T): resistance seen by constant current.  any: largest saving of any program (Theorem 1).  half: extra heat of 10 s periods at duty 1/2, time domain."""
import numpy as np, sys
from math import expm1, exp, sinh, sqrt, pi
lt = np.linspace(-20, 22, 500); W = [(1.951*exp(v/2)/pi*(lt[1]-lt[0]), exp(v)) for v in lt]
C = {"A": (22.421, [(2.602, 2.602e-3*.354)]+W), "B": (float(sys.argv[1]) if len(sys.argv) > 1 else 74.46, [(46.69, .04669*703.6), (49.84, .04984*4475)]),
     "C": (127., [(141., .141*8199), (30.4, .0304*1315)])}
def cc(x): return (x+expm1(-x))/x**2 if x > .02 else .5-x/6+x*x/24-x**3/120
def train(N, x, d):
    y = x/N; a = d*y
    if y > 600: return cc(a)/N
    u = -expm1(-x); A = (N-u/-expm1(-y))/expm1(y) if y > 1e-6 else N*(N-1)/2
    return (N*cc(a)+A*(2*sinh(a/2)/a)**2)/N**2
W0 = C["A"][1][1:]; print("Warburg sum against 4/3 sqrt(T/pi): %.5f" % (sum(R*600/t*cc(600/t) for R, t in W0)/(1.951*4/3*sqrt(600/pi))))
def row(k, T, d=.5, P=10.):
    R0, b = C[k]; rc = R0+sum(R*T/t*cc(T/t) for R, t in b); fl = R0+sum(R/(1+2*t/T) for R, t in b)
    return rc, R0/rc, 100*(1-fl/rc), 100*((R0/d+sum(R*T/t*train(round(T/P), T/t, d) for R, t in b))/rc-1), 100*sum(R*t/2/T*expm1(-T/t)**2 for R, t in b)/rc
if __name__ == "__main__":
    good = 1
    for k in C:
        for T in (600., 1800., 3600.):
            v = row(k, T); good &= v[3] >= 100*v[1]-1e-9 and v[2] <= 12.231
            print("CELL %s min %d Rc %.1f R0/Rc %.3f any %.2f half %.1f after_end %.1f" % ((k, T/60)+v))
    print("RESULT ALL PASSED" if good else "RESULT BROKEN")
