"""Second program, helpers: radial elements in the gauge psi=theta+phi(r) (phi' = a(r), linear on every cell), disc r<1 with Zernike functions.
Trial on a cell: 4 cubic Hermite functions and bubbles b_n = double integral of the Legendre polynomial P_n, n=2..; test: orthonormal Legendre polynomials."""
import numpy as np
from numpy.polynomial import legendre as L
AF, BF, EF = .8, .05, .03
def fall(u, v): w = u-(v+BF)/AF; t = u*(1-u); return t*w/EF, ((1-2*u)*w+t)/EF, -t/(AF*EF)
def tables(x, nb):                                        # values, first, second derivatives of the nb+4 trial functions at x
    h = [np.array([.5, -.75, 0, .25]), np.array([.25, -.25, -.25, .25]), np.array([.5, .75, 0, -.25]), np.array([-.25, -.25, .25, .25])]
    P = np.polynomial.polynomial; T = [np.empty((len(x), nb+4)) for _ in range(3)]
    for d in range(3):
        for i, c in zip((0, 1, nb+2, nb+3), h): T[d][:, i] = P.polyval(x, P.polyder(c, d) if d else c)
        for i in range(nb):
            n = i+2; c = np.zeros(n+3); s = np.sqrt((2*n+1)/2)       # b_n'' = sqrt((2n+1)/2) P_n
            if d == 2: c[n] = s
            elif d == 1: c[n+1] = s/(2*n+1); c[n-1] = -s/(2*n+1)
            else: c[n+2] = s/((2*n+1)*(2*n+3)); c[n] = -s/((2*n+1)*(2*n+3))-s/((2*n+1)*(2*n-1)); c[n-2] = s/((2*n+1)*(2*n-1))
            T[d][:, 2+i] = L.legval(x, c)
    return T
def test(x, nt): return np.array([L.legval(x, [0]*n+[np.sqrt((2*n+1)/2)]) for n in range(nt)])     # nt x len(x)
def zern(m, nj, s):                                       # R, Lap R (without e^{im theta}) and R'(r) of the orthonormal (r dr) Zernike functions, |m|+2j, j<nj, at s=r^2
    m = abs(m); y = 2*s-1; a, b = 0, m; P = np.zeros((nj+1, len(s))); P1 = P*0; P2 = P*0; P[0] = 1
    if nj > 0: P[1] = (a-b)/2+(a+b+2)/2*y; P1[1] = (a+b+2)/2
    for n in range(1, nj):
        c = 2*n+a+b; A = (c+1)*(c+2)/(2*(n+1)*(n+a+b+1)); B = (a*a-b*b)*(c+1)/(2*(n+1)*(n+a+b+1)*c) if c else 0.; C = (n+a)*(n+b)*(c+2)/((n+1)*(n+a+b+1)*c)
        P[n+1] = (A*y+B)*P[n]-C*P[n-1]; P1[n+1] = (A*y+B)*P1[n]+A*P[n]-C*P1[n-1]; P2[n+1] = (A*y+B)*P2[n]+2*A*P1[n]-C*P2[n-1]
    P, P1, P2 = P[:nj], 2*P1[:nj], 4*P2[:nj]; r = np.sqrt(s); nn = np.sqrt(2*(m+2*np.arange(nj)+1.))[:, None]
    return nn*r**m*P, nn*r**m*(4*s*P2+4*(m+1)*P1), nn*(m*r**(m-1)*P if m else 0*P)+nn*r**m*2*r*P1
def gauge(nodes, aser, rs=8.):                            # node values of a(r): 0 at r=1, series value beyond
    A = lambda r: sum(c*r**-j for j, c in enumerate(aser[:9])); return np.array([A(max(r, rs))*np.tanh((r-1)/1.5) for r in nodes])
