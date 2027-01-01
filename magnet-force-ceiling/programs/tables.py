# Tables for users; relaxed optimum beyond the thresholds (value and dual bound); constant for lossy superconductors; one device; motor. mu0 = J = h = 1.
import numpy as np, math, resource
MU = 4e-7*math.pi
phi = lambda r: (r/(1+r))**2*(1+r)**(-2/r)
k = np.geomspace(2e-4, 40, 24001); n = np.arange(1, 60)[:, None]
def best(f): i = np.argmax(f); return f[i], 2*np.pi/k[i]
def blocks(N, r):
    m = 1+N*np.arange(0, 12)[:, None]; s = np.sin(np.pi*m/N)/(np.pi*m/N); return best((s**2*(1-np.exp(-m*k*r))**2*np.exp(-2*m*k)).sum(0))
odd = np.arange(1, 40, 2)[:, None]
plain = lambda r: best((4/(np.pi*odd)**2*(1-np.exp(-odd*k*r))**2*np.exp(-2*odd*k)).sum(0))
iron = lambda r: best((4/(np.pi*odd)**2*(np.exp(-odd*k)*(1-np.exp(-2*odd*k*r))/(1+np.exp(-2*odd*k*(1+r))))**2).sum(0))
print('D/h | Phi | pressure at 1.3 T (kPa) | wave/h | of the ceiling: 4 blocks, 8 blocks, plain, plain on ideal iron (their waves/h)')
for r in (.5, 1, 2, 2.5, 3, 5, 8, 10, 16):
    a, b, c, d = blocks(4, r), blocks(8, r), plain(r), iron(r); p = phi(r)
    print('%5.1f | %.4f | %4.0f | %6.2f | %.3f %.3f %.3f %.3f (%.1f %.1f %.1f %.1f)' % (r, p, 1.69/MU*p/1e3, 2*np.pi*r/math.log(1+r), a[0]/p, b[0]/p, c[0]/p, d[0]/p, a[1], b[1], c[1], d[1]))
def relaxed(r, a, kmax=12., nk=260, ns=260, it=6000):   # max of sum k^a (int e^{-ks} m_k ds)^2 with sum_k m_k(s)^2 <= 1
    e = np.geomspace(1, 1+r, ns+1); s = (e[1:]+e[:-1])/2; ds = np.diff(e); K = np.geomspace(.3/(1+r), kmax, nk); K[np.argmin(abs(K-math.log(1+r)/r))] = math.log(1+r)/r
    E = np.exp(-np.outer(K, s)); m = E**.5*np.sqrt(K)[:, None]; m /= np.sqrt((m**2).sum(0))
    for _ in range(it): g = (K**a*(E*m*ds).sum(1))[:, None]*E; w = np.sqrt((g**2).sum(0)); m = g/w
    val = (K**a*(E*m*ds).sum(1)**2).sum(); w = (w+1e-12*w.max()); return val, max(kk**a*(np.exp(-2*kk*s)/w*ds).sum() for kk in np.geomspace(.01/(1+r), 30, 3000))*(w*ds).sum()
print('relaxed optimum of the force beyond the threshold: D/h, attained in the relaxed problem, dual bound, Halbach, log bound')
for r in (10., 16.387, 25., 100., 1000.): v, d = relaxed(r, 2); print('  %7.3f %.4f %.4f %.4f %.4f' % (r, v, d, phi(r), math.log(1+r)/4))
one3 = lambda r: max(k*np.exp(-2*k)*(1-np.exp(-k*r))**2)
print('stiffness: D/h, relaxed optimum, dual bound, best single wave, bound (1-1/(1+r))/4')
for r in (2., 7.5, 10.): v, d = relaxed(r, 3); print('  %5.2f %.4f %.4f %.4f %.4f' % (r, v, d, one3(r), .25*r/(1+r)))
# constant C(r): any pattern, any passive superconductor, straight approach
def passive(r, rng):
    s = np.linspace(1, 1+r, 801); d = np.concatenate([np.linspace(0, 20, 1601), np.geomspace(20.05, 2e4, 900)]); kk = np.concatenate([np.geomspace(1e-3, .05, 30), np.linspace(.055, 4, 320)]); tr = lambda y, x: ((y[..., 1:]+y[..., :-1])/2*np.diff(x)).sum(-1); k0 = math.log(1+r)/r; E1 = np.exp(-2*np.outer(kk, s)); E2 = np.exp(-2*np.outer(kk, d))
    def val(q):
        w = np.exp(-q[0]*k0*s); l = np.exp(-q[1]*k0*d)+abs(q[2])/(1+k0*d/abs(q[3]))**2; return (kk**2*.5*kk*(tr(l, d)+tr(E2/l, d))*tr(E1/w, s)).max()*tr(w, s)/phi(r)
    q = min((np.array(t) for t in [(1., 1.05, .02, 3.), (1., 1.2, .1, 2.), (1., 1.5, .3, 1.5), (1., 2., .6, 1.5), (1., 1.1, .05, 6.)]), key=val); f = val(q); st = .15
    for i in range(900):
        p = q*(1+st*rng.standard_normal(4)); g = val(p)
        if g < f: q, f = p, g; st = min(.3, st*1.3)
        else: st = max(.004, st*.97)
    return f
rg = np.random.default_rng(1); print('any passive superconductor, straight approach, any pattern: safe constant over Phi: ' + ', '.join('D/h %g: %.3f' % (r, passive(r, rg)) for r in (.5, 1., 2., 5., 10.)))
# device 1: radial bearing of 2006, two arrays, inner ring radii 20-25, outer 26-31, height 20 mm, M = 950 kA/m; radial stiffness = half of (normal stiffness per area x area)
J = MU*950e3; g, D, H, Rm = 1e-3, 5e-3, 20e-3, 25.5e-3; A = 2*np.pi*Rm*H; h = g/2; u = J*J/MU/h*A/2/1e3
v, d = relaxed(10., 3); print('bearing: J %.4f T; best single wave %.0f, dual bound for all patterns %.0f, closed bound %.0f N/mm; printed 226 265 418 511 613; 613/bound %.3f' % (J, u*one3(10.), u*d, u*.25*10/11, 613/(u*d)))
th = np.radians(np.arange(40)*29.); z = np.linspace(-.3, .3, 60001); kk = np.linspace(-9000, 9000, 18001)   # planar stack of 40 slices of 0.5 mm turning by 29 degrees, same outer size
xc = (np.arange(40)+.5)*.5e-3; ft = (np.exp(-1j*np.outer(kk, xc))@np.exp(1j*th))*.5e-3*np.sinc(kk*.5e-3/2/np.pi); pw = np.where(kk > 0, abs(ft)**2, 0); pw2 = np.where(kk < 0, abs(ft)**2, 0); q = abs(kk); S = lambda p: (q*np.exp(-q*g)*(1-np.exp(-q*D))**2*p).sum()*(kk[1]-kk[0])/2/np.pi
print('   the same stack unrolled, own sum: %.0f N/mm' % (J*J/MU*max(S(pw), S(pw2))*2*np.pi*Rm/2/1e3))
for D, g, t in ((10, 1, 5), (5, 1, 3), (20, 1, 10), (40, 1, 2)):   # motor, mm
    qf = lambda k: (1-np.exp(-2*k*t))/(2*k); f = qf(k)*np.exp(-2*k*g)*(1-np.exp(-k*D))**2; i = np.argmax(f); k1 = k[i]; kk = k[k < 12]; u = 2*kk-k1; I = np.where(abs(u) < 1e-9, D, (np.exp(-u*g)-np.exp(-u*(g+D)))/np.where(abs(u) < 1e-9, 1, u)); w = (np.exp(-k1*g)-np.exp(-k1*(g+D)))/k1
    print('motor %d/%d/%d mm: max %.4f mm at wave %.1f mm, one-wave test %.4f; loss for 50 kPa at 1.4 T, 3.45e-8 ohm m: %.0f kW/m2' % (D, g, t, f[i], 2*np.pi/k1, (kk**2*qf(kk)*I).max()*w/f[i], 2*3.45e-8*50e3**2/(1.96*f[i]*1e-3)/1e3))
print('peak MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
