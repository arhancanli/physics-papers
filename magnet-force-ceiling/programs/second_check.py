# Independent check of the numbers (floating point, numpy): real-space fields instead of Fourier sums, another algorithm for the relaxed optimum.
import numpy as np, math
mu = 4e-7*math.pi; phi = lambda r: (r/(1+r))**2*(1+r)**(-2/r); gx, gw = np.polynomial.legendre.leggauss(60); J, h = 1.4, .01
def force(ang, W, D, periodic):           # magnet blocks as charged sheets (Gauss points); pressure of the mirror field on the superconductor per area of magnet
    w = W/len(ang); X = (np.arange(720)+.5)/720*W if periodic else np.linspace(-60*h, W+60*h, 12001); B = np.zeros(len(X), complex)
    for j, a in enumerate(ang):
        x, y, xs, ys = J*math.cos(a), J*math.sin(a), j*w+w*(gx+1)/2, h+D*(gx+1)/2
        for z, q in ((xs+1j*h, -y*w/2*gw), (xs+1j*(h+D), y*w/2*gw), (j*w+1j*ys, -x*D/2*gw), (j*w+w+1j*ys, x*D/2*gw)):
            d = X[:, None]-z[None, :]; B += (q/(2*W)/np.tan(np.pi*d/W) if periodic else q/(2*np.pi*d)).sum(1)
    return ((2*B.real)**2).sum()*(X[1]-X[0])/W/(2*mu)
turn = lambda N, n: [[s*2*math.pi*j/N+.3*(n > N) for j in range(n)] for s in (1, -1)]
print('blocks over a flat ideal superconductor, J = 1.4 T, gap 10 mm, wave of the formula')
for r in (1, 2, 5):
    lam = 2*math.pi*r*h/math.log(1+r); c = J*J/mu*phi(r); f = [max(force(a, lam, r*h, True) for a in turn(N, N)) for N in (4, 8)]; e = max(force(a, 2*lam, r*h, False) for a in turn(8, 16))
    print('  D/h %d: ceiling %.1f kPa; 4 blocks %.1f kPa = %.3f; 8 blocks %.1f kPa = %.3f; finite array two waves wide %.3f' % (r, c/1e3, f[0]/1e3, f[0]/c, f[1]/1e3, f[1]/c, e/c))
def sup(r, q, it, nk=400, ns=400):        # largest force when only the mean square of M at each height is limited: value reached, bound by the dual weight
    e = np.geomspace(1, 1+r, ns+1); s = np.sqrt(e[1:]*e[:-1]); ds = np.diff(e); k = np.geomspace(.05/(1+r), 25, nk); G = (q(k)*k**2)[:, None]*np.exp(-2*np.outer(k, s)); nu = np.ones(nk)/nk
    for _ in range(it): g = np.sqrt(nu@G); v = (g*ds).sum(); nu = nu*((G/g)@ds)/v; nu /= nu.sum()
    g = np.sqrt(nu@G); v = (g*ds).sum(); kk = np.geomspace(.01/(1+r), 40, 3000); return v*v, ((q(kk)*kk**2)*((np.exp(-2*np.outer(kk, s))/g)@ds)).max()*v
for r in (16.387, 25, 100, 1000): a = sup(r, lambda k: 1+0*k, 3000); print('  relaxed, flat, D/h %g: %.3f, dual bound %.3f, formula %.3f' % (r, *a, phi(r)))
for r in (10, 13, 16): print('  any shape, left part of (6), D/h %g: at most %.3f of the formula' % (r, min(sup(r, lambda k: .5+.25*(k/K+K/k), 1000)[1] for K in np.array([.9, 1, 1.05, 1.1, 1.2])*math.log(1+r)/r)/phi(r)))
K = np.geomspace(1e-3, 6, 1500); z = lambda a, b: ((np.exp(-K*a)-np.exp(-K*b))**2).max()   # a real pattern: two stacked one-wave layers, each at its own best wave
for r in (25, 60, 70, 100): v, a = max((z(1, a)+z(a, 1+r), a) for a in np.geomspace(1.05, .9*(1+r), 120)); print('  two stacked one-wave layers, D/h %g: %.3f (border at %.1f h), formula %.3f' % (r, v, a, phi(r)))
K = np.linspace(.02, 8, 8000); o = np.arange(1, 60, 2)[:, None]
for r in (.1, .25, .5, 1, 2): print('  up/down blocks on ideal iron, D/h %g: %.2f of the formula for the magnets alone' % (r, (4/(np.pi*o)**2*(np.exp(-o*K)*(1-np.exp(-2*o*K*r))/(1+np.exp(-2*o*K*(1+r))))**2).sum(0).max()/phi(r)))
def lossy(r, it=1500, nk=240, ns=240):    # Theorem 6 for every pattern: weights w(s), l(x) from an alternating search, then the bound they prove
    e = np.geomspace(1, 1+r, ns+1); s = np.sqrt(e[1:]*e[:-1]); ds = np.diff(e); xe = np.concatenate([[0], np.geomspace(.01, 1e6, 700)]); x = (xe[1:]+xe[:-1])/2; dx = np.diff(xe)
    k = np.concatenate([np.geomspace(1e-5, .02/(1+r), 40), np.geomspace(.021/(1+r), 15, nk)]); S2 = np.exp(-2*np.outer(k, s)); X2 = np.exp(-2*np.outer(k, x)); nu = np.exp(-4*np.log(k/(math.log(1+r)/r))**2); nu /= nu.sum(); l = np.exp(-math.log(1+r)/r*x)+.02/(1+x)**1.5; best = 99.
    for i in range(it):
        q = .5*k*((l*dx).sum()+(X2/l)@dx); G = (q*k**2)[:, None]*S2; g = np.sqrt(nu@G); v = (g*ds).sum(); c = (G/g)@ds/v; best = min(best, c.max()*v*v)
        nu = nu*c**.5; nu = np.maximum(nu/nu.sum(), 1e-12); p = (nu/q*k)@X2; l = l**.9*((p/p[0])**.5+5e-3/(1+x)**1.5)**.1
    return best/phi(r)
print('  losses, straight approach, every pattern: at most ' + ', '.join('%.3f (D/h %g)' % (lossy(r), r) for r in (.5, 1, 2, 5, 10))+'; the paper prints the safe values of tables.py')
