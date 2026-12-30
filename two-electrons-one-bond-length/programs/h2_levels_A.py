# certificate: h1+h2 (two H2+ ions) has at most one level below lam = z - 1/R in the sector (symmetric, Sigma_g^+)
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import numpy as np, math
from flint import arb
from h2p_grid_A import fsolve, enclose
from h2p_mid_A import pivots_X
def al2(l, m): return arb((l+1)**2-m*m)/((2*l+1)*(2*l+3))
def countN(A, q, l0, m):
    """number of eigenvalues above A of L_m + q eta^2 on l = l0, l0+2, ..."""
    K = int(math.sqrt(float(q.mid())))+16; l = l0+2*K; lo = A+l*(l+1)-q
    if not lo > 0: raise ValueError('tail')
    dg = lambda l: al2(l, m)+(al2(l-1, m) if l > m else 0)
    s = lo.union(A+l*(l+1)-q*dg(l)); c = 0
    for k in range(K-1, -1, -1):
        l = l0+2*k; s = A+l*(l+1)-q*dg(l)-q*q*al2(l, m)*al2(l+1, m)/s
        if s < 0: c += 1
        elif not s > 0: raise ValueError('undecided')
    return c
def countM(A, R, q):
    p = q.sqrt(); K = max(int(40/math.sqrt(float(q.mid())))+10, 24)
    while not (R/p < K and A > -q+2*R-2*p*(2*K+1)): K += 10
    s, o, c = pivots_X(A, R, q, p, K)
    if not (s[0] > 0 or s[0] < 0): raise ValueError('undecided')
    return c
def fl(R, q, m=0):
    n = np.arange(90.); p = math.sqrt(q); sg = R/p
    M = np.diag(-q+2*R-4*p*(n+.5)-(2*n+1)**2/2-.5+sg*(2*n+1)); o = (n[:-1]+1)*(n[:-1]+1-sg); M += np.diag(o, 1)+np.diag(o, -1)
    def Nn(l0, m):
        l = l0+2*np.arange(30.); a = lambda l: ((l+1)**2-m*m)/((2*l+1)*(2*l+3)); d = a(l)+np.where(l > m, a(l-1), 0); o = np.sqrt(a(l[:-1])*a(l[:-1]+1))
        return np.linalg.eigvalsh(np.diag(-l*(l+1)+q*d)+q*(np.diag(o, 1)+np.diag(o, -1)))[::-1]
    return np.linalg.eigvalsh(M)[::-1], Nn
def pair_below(R, q, iM, iN, l0, m, Mf, Nf):
    """prove M_iM(R,q) + N_iN(q) <= 0 (then the level (iM,iN) of H2+ is not below -2q/R^2)"""
    A = arb(float((Nf[iN]-Mf[iM])/2))
    return Mf[iM]+Nf[iN] < 0 and countN(A, arb(q), l0, m) <= iN and countM(-A, arb(R), arb(q)) <= iM
def certify(R, z):
    """R, z floats (exact binary numbers). True if at most one level of h1+h2 lies below z - 1/R in the sector"""
    Rb = arb(R); lam = arb(z)-1/Rb; q0, N0, _ = fsolve([R]); en = enclose(R, float(q0[0]), float(N0[0])); e1 = -2*en[1]/Rb**2          # lower bound of the lowest level
    if not lam < e1: return False, 'essential spectrum'
    # (i) every level except the lowest is >= lam/2: q_u = -R^2 lam/4, take a slightly smaller q (higher energy) to be safe: need M+N<=0 at q <= q_u
    qu = float((-Rb**2*lam/4).lower())*(1-1e-12); Mf, Nn = fl(R, qu)
    ev, od, m1a, m1b = Nn(0, 0), Nn(1, 0), Nn(1, 1), Nn(2, 1)
    r = [pair_below(R, qu, 1, 0, 0, 0, Mf, ev), pair_below(R, qu, 0, 1, 0, 0, Mf, ev), pair_below(R, qu, 0, 0, 1, 0, Mf, od), pair_below(R, qu, 0, 0, 1, 1, Mf, m1a), pair_below(R, qu, 0, 0, 2, 1, Mf, m1b)]
    # (ii) second sigma_g level >= lam - e1
    d = lam-e1; qg = float((-Rb**2*d/2).lower())*(1-1e-12); Mg, Ng = fl(R, qg); eg = Ng(0, 0)
    r += [pair_below(R, qg, 1, 0, 0, 0, Mg, eg), pair_below(R, qg, 0, 1, 0, 0, Mg, eg)]
    return all(r), r
def certify2(R, z):
    """at most TWO levels of h1+h2 below z - 1/R in the sector: all pairs without 1sigma_g are >= 2 e(second level); with 1sigma_g the partner is sigma_g: (0,0), (1,0) allowed, (0,1) and (2,0) not"""
    Rb = arb(R); lam = arb(z)-1/Rb; q0, N0, _ = fsolve([R]); en = enclose(R, float(q0[0]), float(N0[0])); e1 = -2*en[1]/Rb**2
    if not lam < e1: return False, 'essential spectrum'
    qu = float((-Rb**2*lam/4).lower())*(1-1e-12); Mf, Nn = fl(R, qu); ev, od, m1a, m1b = Nn(0, 0), Nn(1, 0), Nn(1, 1), Nn(2, 1)
    r = [pair_below(R, qu, 1, 0, 0, 0, Mf, ev), pair_below(R, qu, 0, 1, 0, 0, Mf, ev), pair_below(R, qu, 0, 0, 1, 0, Mf, od), pair_below(R, qu, 0, 0, 1, 1, Mf, m1a), pair_below(R, qu, 0, 0, 2, 1, Mf, m1b)]
    d = lam-e1; qg = float((-Rb**2*d/2).lower())*(1-1e-12); Mg, Ng = fl(R, qg); eg = Ng(0, 0)
    r += [pair_below(R, qg, 0, 1, 0, 0, Mg, eg), pair_below(R, qg, 2, 0, 0, 0, Mg, eg)]
    return all(r), r
if __name__ == '__main__':
    E = {.36: .1, .5: -.5266, .8: -1.02006, 1.4: -1.1749, 2.0: -1.139, 2.6: -1.0868, 2.8: -1.0716, 2.9: -1.0644, 3.0: -1.0583}
    print({R: certify(R, z)[0] for R, z in E.items()}); print('must be False (z far too high):', certify(1.4, -.9)[0], certify(2.0, -.9)[0])
