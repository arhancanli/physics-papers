# Program B: at most two levels of h1+h2 in the sector S below z(R) - 1/R for ALL R of each of the ten intervals (Section 8.1), by the counts of h2_levels_B.py; z(R) is a straight line per interval
import sys, os, json, math; H = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, H)
import numpy as np
TAB = json.load(open(os.path.join(H, 'data', 'levels_float.json'))); XS = np.array([v['R'] for v in TAB]); P3 = np.array([v['pairs'][2] for v in TAB])
def zline(a, b):
    """a straight line z(R) = z0 + z1 (R-a) below (third pair level + 1/R) - .004 on [a, b] (guess; proved by the level counts)"""
    g = np.linspace(a, b, 200); p = np.interp(g, XS, P3)-.004-1.5*(np.interp(g, XS, np.gradient(np.gradient(P3, XS), XS))*.0) ; z1 = round((p[-1]-p[0])/(b-a), 5); z0 = math.floor((p-z1*(g-a)).min()*1e5)/1e5; return z0, z1
def levels(a, b, step, z0, z1, a0, out):
    """at most two levels of h1+h2 in S below z(R)-1/R for all R in [a, b]: R S_k(R) does not increase in R (levels of T/R + V), so counting at the right end Rb of a cell below lam = max over the cell of R (z(R)-1/R)/Rb is enough"""
    from h2_levels_B import countX, countY; from h2p_B import enclose
    def not_above(R, q, iM, iN, eps, m):
        """as in h2_levels_B, with a larger range of the separation constant A (large R): some A with N_iN(q) <= A and M_iM(R,q) <= -A"""
        A = np.linspace(-14, 46, 6001)+.003
        for _ in range(3):
            qq = np.full(len(A), q); cy = countY(qq, A, eps, m); cx = countX(np.full(len(A), R), qq, -A); g = (cy >= 0) & (cy <= iN)
            if (g & (cx >= 0) & (cx <= iM)).any(): return True
            if not g.any(): return False
            c = A[g].min(); w = A[1]-A[0]; A = np.linspace(c-w, c+w, 801)
        return False
    f = open(out, 'w'); Rb = b; bad = 0; n = 0
    while Rb > a+1e-9:
        Ra = max(a, Rb-step); w = lambda R: R*(z0+z1*(R-a0))-1; lam = max(w(Ra), w(Rb), w(min(max((a0*z1-z0)/(2*z1), Ra), Rb)) if z1 else -9e9)/Rb+1e-9; lo, hi = enclose(np.array([Rb])); e1 = -2*float(hi[0] if hasattr(hi, '__len__') else hi)/Rb**2-1e-12
        qg, qu = -Rb*Rb*(lam-e1)/2*(1-1e-12), -Rb*Rb*lam/4*(1-1e-12); ok = 2*e1 <= lam < e1 and all(not_above(Rb, qg, *t) for t in ((1, 0, 0, 0), (0, 1, 0, 0), (1, 0, 1, 0), (0, 1, 1, 0))) and all(not_above(Rb, qu, *t) for t in ((0, 0, 0, 1), (0, 0, 1, 1)))
        f.write(json.dumps({'Ra': Ra, 'Rb': Rb, 'lam': lam, 'e1': e1, 'ok': bool(ok)})+'\n'); f.flush(); bad += not ok; n += 1; Rb = Ra
    print('RESULT levels B [%g, %g]: %d cells, not certified %d : %s' % (a, b, n, bad, 'OK' if not bad else 'FAIL'), flush=True)
if __name__ == '__main__':
    E = [2.7, 3.3, 4, 4.8, 5.8, 7, 8.2, 9.6, 11, 12.5, 14.1]
    for i, (a, b) in enumerate(zip(E, E[1:])): z0, z1 = zline(a, min(b, 14)); levels(a, b, .004 if a < 3 else .01, z0, z1, a, '%s/lev%02d.jsonl' % (sys.argv[1], i+1))      # argument: folder for the level cells
