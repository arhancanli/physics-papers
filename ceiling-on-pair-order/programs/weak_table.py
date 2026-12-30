"""Program for the numerical table (1.4):  |U| N_d(T) < 2 for EVERY T >= T0 up to the ceiling of Theorem 1, where
N_d(T) = sup_mu int_0^beta dtau sum_x |C_mu(x,tau)| on Z^d, t = 1.   With s = tau/beta, F_s(X) = e^{-sX}/(1+e^{-X}), X = beta eps(k) - m, m = beta mu >= 0.
Cells in (beta, m), chosen by bisection.  Double precision; every truncation error is bounded as described in the section on weak coupling; the factor
1+1e-9 stands for the rounding (this is not interval arithmetic).    --control: |U| raised by 12 per cent, must fail."""
import sys, numpy as np, scipy.fft as sf
def prove(d, T0, cap, U, L, nt, N1):
    n = L//2; c = -2*np.cos(np.pi*np.arange(n+1)/n); e = c; m1 = np.full(n+1, 2.); m1[0] = m1[-1] = 1; w = m1
    for _ in range(d-1): e = np.add.outer(e, c); w = np.multiply.outer(w, m1)
    ax = tuple(range(1, d+1)); s = np.linspace(0, 1, nt+1); tr = np.full(nt+1, 1/nt); tr[0] = tr[-1] = .5/nt; ss = s.reshape((-1,)+(1,)*d)
    K2 = N1*((1+N1)**2+N1*N1); th = .9*np.pi; count = 0; worst = 0.                      # N1: assumed bound of sum_x |F_s|, confirmed in every cell
    def norms(b, m):
        q = np.arcsinh(th/(2*d*b)); tail = 2*d*(1/np.tanh(q/2))**(d-1)*2*np.exp(-q*L/2)/(1-np.exp(-q))/np.sin(th)            # images of F
        dX = 1+1/np.sin(th); de = 2*d*np.cosh(q)                                          # on the shifted contour |F'/F| <= dX, |eps| <= de
        l1 = lambda F, f: (np.abs(sf.dctn(F, type=1, axes=ax, overwrite_x=True))*w).reshape(nt+1, -1).sum(1)/(2*n)**d+tail*f
        x = b*e-m; lf = np.logaddexp(0, -x); F = np.exp(-ss*x-lf); G = F*(np.exp(-x-lf)-ss); return l1(F, 1), l1(G.copy(), dX), l1(G*e, dX*de)
    def cell(b, hb, m, hm):                                                               # bound of |U| N/2 on the cell, or inf
        g, gm, gb = norms(b, m); G = (g+hm*gm+hb*gb+(2*d*hb+hm)**2/2*K2)*(1+1e-9)
        if G.max() >= N1: return np.inf
        K = 2*d*(b+hb)+m+hm; return U/2*(b+hb)*(tr*G).sum()*(1+K*K*np.exp(K/nt)/nt**2/12)
    b = 1/T0; hb = .01
    while b > 1/cap:                                                                      # strips [b-2hb, b], going down in beta
        m = 0.; hm = .1; bad = False
        while m < b*(2*d+U/2):                                                            # |mu| > 2d + U/2: N <= 1/(|mu|-2d)
            v = cell(b-hb, hb, m+hm, hm); count += 1
            if v < 1: worst = max(worst, v); m += 2*hm; hm = min(1.5*hm, .5)
            elif hm > .012: hm /= 2
            else: bad = True; break
        if bad:
            hb /= 2
            if hb < 5e-4: return False, 1/b, count, worst
        else: b -= 2*hb; hb = min(1.4*hb, .03)
    return True, 1/b, count, worst
rows = ((3, 3., 3.9, 6.6, 32, 24, 1.5), (3, 2., 3.9, 3.4, 40, 24, 1.9), (3, 1.5, 3.9, 2.1, 48, 24, 2.3), (3, 1., 3.9, 1., 72, 28, 3.2),
        (2, 2., 2.34, 4.8, 32, 24, 1.5), (2, 1., 2.34, 1.7, 56, 28, 2.), (2, .5, 2.34, .6, 128, 48, 3.))
if __name__ == "__main__":
    f = 1.12 if "--control" in sys.argv else 1.; ok = []
    for r in rows:
        a = prove(*r[:3], f*r[3], *r[4:]); ok.append(a[0]); print("d %d every T >= %.1f t, |U| <= %.3f t: %s (reached T = %.3f t, %d cells, largest |U| N/2 %.4f)" % (r[0], r[1], f*r[3], "yes" if a[0] else "no", *a[1:]), flush=True)
    if f > 1: print("CONTROL not provable, as it must be" if not any(ok) else "CONTROL PASSED: ERROR"); sys.exit(1)
    print("RESULT weak_table:", "PASSED (double precision with error terms)" if all(ok) else "FAILED"); sys.exit(0 if all(ok) else 1)
