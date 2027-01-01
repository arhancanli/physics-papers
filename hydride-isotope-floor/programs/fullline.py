#!/usr/bin/env python3
"""Program 2. Second way to the same numbers: gap equation on all frequencies, positive and negative, not symmetrized; normal modes instead of a
matrix inverse; self-energy as a direct sum over 8000 frequencies. Reads the T_c values printed by program 1 and tests that the largest real
eigenvalue of the gap equation is 1 there, within 2 parts in 10000 of T_c, and below 1 at twelve higher temperatures. usage: fullline.py matrix.log"""
import os, sys, math
for v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"): os.environ.setdefault(v, "1")
import numpy as np
TOL = 2e-4                                                          # the programs end the self-energy sum and the soft edge at different places
# name: density ratio is 1; lam_heavy, lam_light, heavy and light phonon energy, repulsion, edge, soft edge or not
SETS = {"A": ([[0.]], [[2.]], .3, 1., [[0.]], 5., 0), "B": ([[1.]], [[1.]], .2, 1., [[0.]], 5., 0), "C": ([[1.]], [[1.]], .2, 1., [[.1]], 5., 0),
 "D": ([[0., .5], [.5, 0.]], [[1.5, 0.], [0., 1.5]], .3, 1., [[.3, .0], [.0, .3]], 5., 0),
 "E": ([[0., 1.455], [1.455, 0.]], [[2.899, 0.], [0., 2.899]], .812, 1., [[.194, .968], [.968, .194]], 3., 0),
 "F": ([[0., .641], [.641, 0.]], [[.567, 0.], [0., .567]], .146, 1., [[.846, .969], [.969, .846]], 10., 0)}
def kappa(key, T, h, l):
    cut = key[0] == "Z"                                              # S:lam:mu:W soft edge, Z:lam:mu:W self-energy only up to the edge; one mode
    if key[1:2] == ":": p = [float(x) for x in key[2:].split(":")]; lh, ll, oh, ol, U, W, soft = [[0.]], [[p[0]]], 1., 1., [[p[1]]], p[2], key[0] == "S"
    else: lh, ll, oh, ol, U, W, soft = SETS[key]
    lh, ll, U = map(np.array, (lh, ll, U)); b = len(U); x = W/(math.pi*T); N = int((40*x+1)/2) if soft else int((x+1+1e-9)/2)
    if N < 1: return -1.
    m = np.arange(-N, N); w = math.pi*T*(2*m+1); far = m if cut else np.arange(-4000, 4000); oh2, ol2 = oh*oh/h, ol*ol/l
    pair = lambda i, j, nu: lh[i, j]*oh2/(oh2+nu**2)+ll[i, j]*ol2/(ol2+nu**2)
    f = 1/np.sqrt(1+(w/W)**2) if soft else np.ones(2*N); K = np.zeros((2*N*b, 2*N*b))
    for i in range(b):
        Z = 1+math.pi*T/w*np.concatenate([sum((pair(i, j, 2*math.pi*T*(part[:, None]-far))*np.sign(far+.5)).sum(1) for j in range(b)) for part in np.array_split(m, 1+len(m)//40)])
        for j in range(b): K[i*2*N:(i+1)*2*N, j*2*N:(j+1)*2*N] = (pair(i, j, w[:, None]-w)-U[i, j]*f[:, None]*f)*math.pi*T/np.abs(w)/Z[:, None]
    e = np.linalg.eigvals(K); e = e[np.abs(e.imag) < 1e-9].real; return e.max()
def main():
    good = True; n = 0; last = None
    for line in open(sys.argv[1]):
        if not line.startswith("TC "): continue
        _, key, h, l, T = line.split()[:5]; h, l, T = float(h), float(l), float(T)
        a, c = kappa(key, T*(1-TOL), h, l), kappa(key, T*(1+TOL), h, l); up = max(kappa(key, T*1.12**k, h, l) for k in range(1, 13))
        ok = a >= 1 > c and up < 1; good &= ok; n += 1; print("%s %s masses x %g %g: T_c %.6f, eigenvalue just below %.6f, just above %.6f, largest further above %.3f" % ("ok" if ok else "BROKEN", key, h, l, T, a, c, up), flush=True); last = (key, h, l, T)
    key, h, l, T = last; wrong = kappa(key, T*1.001, h, l) >= 1; good &= not wrong; print("ok a T_c raised by one part in a thousand is refused (must fail)" if not wrong else "BROKEN control")
    import resource; x = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss; print("peak MB %.0f" % (x/1048576 if sys.platform == "darwin" else x/1024)); print("values", n); print("RESULT ALL PASSED" if good and n else "RESULT FAILED")
if __name__ == "__main__": main()
