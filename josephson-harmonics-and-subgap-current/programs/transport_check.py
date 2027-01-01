#!/usr/bin/env python3
"""transport_check.py OUT.json : multiple Andreev current of one channel (two BCS leads, point contact, Keldysh functions in Floquet space)
against its second harmonic (Matsubara integrals). Unit of the current: (2e/h) Delta; voltages in Delta/e. Floating point."""
import sys, json, resource
import numpy as np
bad = []
def say(ok, text):
    print(('PASS ' if ok else 'FAIL ') + text, flush=True)
    if not ok: bad.append(text)
def peak():
    m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10)
    if m > 280: print('FAIL memory', m); sys.exit(3)
    return m
pi = np.pi; KP = 2/(15*pi); gl = np.polynomial.legendre.leggauss
x0, w0 = gl(400); th = (x0+1)*pi/4; OM = np.tan(th); WO = w0*pi/4/np.cos(th)**2
def second(t, D1=1., D2=1., T=0., level=None):
    """|E_2| per channel = int dw/(2 pi) z^2 (T = 0) or kT times the Matsubara sum; level = (gamma, eps, tau0): resonant level without interaction"""
    t = np.atleast_1d(np.asarray(t, float))[:, None]
    if T == 0: om, wt = OM[None, :], WO/pi
    else: om = ((2*np.arange(int(40/T))+1)*pi*T)[None, :]; wt = np.full(om.size, 2*T)
    s1, s2 = np.sqrt(om**2+D1**2), np.sqrt(om**2+D2**2); ff, gg = D1*D2/(s1*s2), om**2/(s1*s2)
    if level is None: y = t*ff/(2-t*(1-gg))
    else:
        g, e, t0 = [np.asarray(q, float)[:, None] for q in level]; u = t0*g**2*ff/(om**2*(1+g/s1)**2+e**2+g**2*ff); y = u/(2-u)
    z = y/(1+np.sqrt(np.clip(1-y*y, 0, None))); return z**2@wt
H = lambda t: 2*t**2/(2-t)**2
def mar(t, v, D1=1., D2=1., N=8, K=48, pairs=True):
    """direct current; N = number of side bands, K = nodes per smooth piece of the energy"""
    T = (2-t-2*np.sqrt(1-t))/t if t < 1 else 1.; tt = np.sqrt(T); n = np.arange(-N, N+1); m = n.size; d = 4*m; k = np.arange(m)
    br = np.unique(np.round([0., v]+[(s*D) % v for D in (D1, D2) for s in (1, -1)], 13)); x, w = gl(K); th = (x+1)*pi/4; E, W = [], []
    for a, b in zip(br[:-1], br[1:]):
        if b-a > 1e-9: E.append(a+(b-a)*np.sin(th)**2); W.append(w*pi/4*(b-a)*np.sin(2*th))
    E, W = np.concatenate(E), np.concatenate(W); V = np.zeros((d, d)); i, j = 4*k[:-1], 4*k[1:]+2; V[i, j] = V[j, i] = tt; i, j = 4*k[1:]+1, 4*k[:-1]+3; V[i, j] = V[j, i] = -tt; tot = 0.
    for q in range(0, E.size, 16):
        en = E[q:q+16, None]+n*v; gr = np.zeros((en.shape[0], d, d), complex); gs = np.zeros_like(gr); f = (en < 0)*1.
        for s, D in ((0, D1), (1, D2)):
            zz = en+1e-11j; r = np.sqrt(D*D-zz*zz); i = 4*k+2*s
            for p, o, val in ((0, 0, -zz/r), (1, 1, -zz/r), (0, 1, -D/r*pairs), (1, 0, -D/r*pairs)): gr[:, i+p, i+o] = val; gs[:, i+p, i+o] = f*(val.conj()-val)
        X = np.linalg.inv(np.eye(d)-gr@V); L = X@gs@X.conj().swapaxes(1, 2)
        tot += ((L[:, 4*k[1:]+2, 4*k[:-1]].real.sum(1)+L[:, 4*k[:-1]+3, 4*k[1:]+1].real.sum(1))*W[q:q+16]).sum()
    peak(); return tt*tot
c0 = mar(.37, 1.5, 1e-9, 1e-9, 4)/(.37*1.5); I = lambda *a, **b: mar(*a, **b)/c0
say(abs(mar(.9, .7, 1e-9, 1e-9, 4)/(.63*c0)-1) < 1e-8, 'normal leads: current = transmission times voltage')
def open_channel(v):   # transmission 1: chain of Andreev reflections, independent of the program above
    a = lambda e: np.where(np.abs(e) < 1, 1., (np.abs(e)-np.sqrt(np.clip(e*e-1, 0, None)))**2); y = (np.arange(400000)+.5)/400000; E = -1/y; S = np.zeros_like(E); p, q = np.ones_like(E), np.ones_like(E)
    for k in range(1, 60): S += p-q; p = p*a(E+k*v); q = q*a(E-k*v)
    return v+((1-a(E))*S/y**2).mean()
z = [(I(1., v), open_channel(v)) for v in (.85, 1.1, 1.5)]; say(max(abs(a-b) for a, b in z) < 2e-3, 'open channel against the product formula: ' + ' '.join('%.4f/%.4f' % q for q in z))
def exc(D): R = 1-D; s = np.sqrt(R); return D*D/R*(1-D*D/(2*(1+R)*s)*np.log((1+s)/(1-s)))
z = [(I(D, 40., N=3, K=160)-40*D, exc(D)) for D in (.3, .7)]; say(all(abs(a/b-1) < .07 for a, b in z), 'excess current at 40 Delta/e against the known limit: ' + ' '.join('%.3f/%.3f' % q for q in z))
def pair(v):   # tunnel limit: two quasiparticles at E and 2v-E, virtual state at v-E
    x, w = gl(200); th = (x+1)*pi/4; E = 1+(2*v-2)*np.sin(th)**2; W = w*pi/4*(2*v-2)*np.sin(2*th); q = 2*v-E; return (W*E*q/np.sqrt((E*E-1)*(q*q-1))/(1-(v-E)**2)).sum()
z = [I(.0003, v, K=160)/.0003**2/pair(v) for v in (1.1, 1.3, 1.5, 1.7)]; say(max(z)/min(z) < 1.01, 'tunnel limit: current/t^2 follows the golden rule for two quasiparticles at four voltages (factor %s)' % ' '.join('%.4f' % q for q in z))
# windows
ts = np.concatenate([[.0003, .002, .005, .01, .02, .03, .045, .06, .08], np.arange(.1, .96, .05), [.97, .99, .999, 1.]]); out = {'t': ts.tolist()}; cur, E2 = {}, {}
for D2, vs in ((1., (.85, .9, 1.1, 1.2, 1.5)), (.9, (.85, 1.2, 1.5)), (.8, (.85, 1.2, 1.5))):
    D = np.sqrt(D2); E2[D2] = second(ts, 1., D2)/D
    for v in vs:
        cur[D2, v] = np.array([I(t, v*D, 1., D2) for t in ts])/D
        if v > 1:
            lam, lock = E2[D2]/cur[D2, v], cur[D2, v]/H(ts); out['%g_%g' % (D2, v)] = [lam.tolist(), lock.tolist()]
            print('     gaps 1 and %.1f, voltage %.2f: |E_2|/(h I/2e) at t = 0: %.5f, smallest %.5f (t = %.2f), largest %.5f (t = %.2f), ratio %.2f ; I/(G_A Delta/e) from %.3f to %.3f' % (D2, v, lam[0], lam.min(), ts[lam.argmin()], lam.max(), ts[lam.argmax()], lam.max()/lam.min(), lock.min(), lock.max()), flush=True)
def hull(p, lam, q):   # all distributions: (p, lam) lies in the convex hull of the curve of single channels
    lo, hi = np.inf, -np.inf
    for i in range(p.size):
        for j in range(p.size):
            if p[i] <= q <= p[j] and p[j] > p[i]: y = lam[i]+(lam[j]-lam[i])*(q-p[i])/(p[j]-p[i]); lo, hi = min(lo, y), max(hi, y)
    return lo, hi
QS = (.01, .03, .05, .1, .2, .3, .4, .5, .6, .7, .8, .85)
for D2, a, b in ((1., .9, 1.1), (1., .85, 1.2), (.9, .85, 1.2), (.8, .85, 1.2)):
    p = cur[D2, a]/cur[D2, b]; lam = E2[D2]/cur[D2, b]; rows = [(q,)+hull(p, lam, q) for q in QS if p.min() <= q <= p.max()]; out['pair_%g_%g_%g' % (D2, a, b)] = [p.tolist(), lam.tolist(), rows]
    print('     gaps 1 and %.1f: current ratio p = I(%.2f)/I(%.2f) from %.4f to %.4f; p: smallest to largest |E_2|/(h I/2e) at the higher voltage' % (D2, a, b, p.min(), p.max())); print('       ' + '  '.join('%.2f: %.4f-%.4f' % q for q in rows))
p = cur[1., 1.5]/cur[1., 1.1]; print('     I(1.5)/I(1.1) from %.3f to %.3f ; a resistor gives %.3f' % (p.min(), p.max(), 1.5/1.1)); W = {}
for v, a, b, c, d in ((1.1, .0129, .0240, 1.75, 2.21), (1.2, .0120, .0233, 1.82, 2.39), (1.5, .0090, .0214, 1.98, 3.26)):
    l, k = E2[1.]/cur[1., v], cur[1., v]/H(ts); say(l.min() > a and l.max() < b and k.min() > c and k.max() < d, 'window at %.1f Delta/e: %.4f to %.4f and %.2f to %.2f' % (v, a, b, c, d)); say(l.max() > .95*b and l.min() < 1.05*a, 'control: the first window narrowed by 5 per cent is broken')
say(all(abs((E2[D]/cur[D, v]).max()/(E2[1.]/cur[1., v]).max()-1) < .02 and abs((E2[D]/cur[D, v]).min()/(E2[1.]/cur[1., v]).min()-1) < .02 for D in (.9, .8) for v in (1.2, 1.5)), 'gaps that differ by up to 20 per cent move the windows at 1.2 and 1.5 by less than 2 per cent')
z = [(E2[D]/(.0152*cur[D, 1.2]+.0093*cur[D, .85])).max() for D in (1., .9, .8)]; say(max(z) < 1, 'ceiling from two currents, |E_2| <= (h/2e)(.0152 I(1.2) + .0093 I(.85)), gap ratios 1, .9, .8: %s of it' % ' '.join('%.4f' % q for q in z))
say((E2[1.]/(.0147*cur[1., 1.2]+.0093*cur[1., .85])).max() > 1 and (E2[1.]/(.0152*cur[1., 1.2]+.0085*cur[1., .85])).max() > 1, 'control: .0147 instead of .0152, or .0085 instead of .0093, is broken')
z = [b for q in ('pair_1_0.85_1.2', 'pair_0.9_0.85_1.2', 'pair_0.8_0.85_1.2') for b in out[q][2] if b[0] <= .05]; say(min(b[1] for b in z) > .0136 and max(b[2] for b in z) < .0156, 'if I(.85)/I(1.2) is at most .05, |E_2|/(h I(1.2)/2e) lies between .0136 and .0156 (gap ratios .8 to 1)')
i = I(.1, 1.1, pairs=False, N=4); j = I(.1, 1.1); say(abs(i) < .5*j, 'control: without pairs in the leads the current at 1.1 Delta/e is %.5f instead of %.5f' % (i, j))
# ceiling of the sub-gap conductance: unequal gaps, temperature, resonant level
t = np.concatenate([np.geomspace(1e-4, .1, 60), np.linspace(.1, 1, 400)]); z = [(second(t, 1., D)/(KP*np.sqrt(D)*H(t))).max() for D in (1., .9, .5, .2)]; say(max(z) < 1+1e-6, 'ceiling with sqrt(D1 D2), gap ratios 1, .9, .5, .2: %s of it' % ' '.join('%.4f' % q for q in z))
z = [(second(t, T=T)/(KP*H(t))).max() for T in (.02, .1, .3)]; say(max(z) < 1, 'ceiling at kT = .02, .1, .3 Delta: %s of it' % ' '.join('%.4f' % q for q in z))
rng = np.random.default_rng(5); m = 0
for rep in range(20):
    n = 1000; L = (10**rng.uniform(-3, 2, n), 10**rng.uniform(-3, 2, n)*rng.integers(0, 2, n), rng.uniform(0, 1, n)**.5); m = max(m, (second(np.ones(n), level=L)/(KP*H(L[2]*L[0]**2/(L[0]**2+L[1]**2)))).max())
say(m < 1, '20000 resonant levels without interaction: %.4f of the ceiling' % m)
g, e0 = .5, .5; s = np.sqrt(1+OM**2); k = 2*g*OM/(OM**2+e0**2); u = (k/s)**2/((1+k*OM/s)**2+(k/s)**2); y = u/(2-u); q = ((y/(1+np.sqrt(1-y*y)))**2*WO).sum()/pi
say(q > 1e-4, 'control: two levels at +-Delta/2 whose transmission vanishes at the Fermi energy break the ceiling (|E_2| = %.4f Delta at zero conductance)' % q)
s = .1; x = np.linspace(-pi, pi, 4001)[:-1]; U = -np.cos(x)+.5*s*np.sin(x)**2; ph = x+s*np.sin(x); J = 1+s*np.cos(x); r = (U*np.cos(2*ph)*J).mean()/(U*np.cos(ph)*J).mean(); say(abs(r/(-s/4)-1) < .01, 'series inductance: E_2/E_1 = %.5f, first order %.5f (same sign as the barrier)' % (r, -s/4))
json.dump(out, open(sys.argv[1], 'w')); print('     peak memory %d MB' % peak()); print('RESULT transport_check ' + ('PASSED' if not bad else 'FAILED')); sys.exit(1 if bad else 0)
