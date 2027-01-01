#!/usr/bin/env python3
"""scattering_check.py OUT2.json : the same currents once more from scattering states (Andreev amplitudes at each lead and a scattering matrix, no Keldysh
functions), the windows from them, and what a smeared gap, warm leads and unequal gaps do to the ceilings. Floating point. OUT2.json: output of transport_check.py."""
import sys, json, resource
import numpy as np
bad = []
def say(ok, text):
    print(('PASS ' if ok else 'FAIL ') + text, flush=True)
    if not ok: bad.append(text)
pi = np.pi; gl = np.polynomial.legendre.leggauss; KP = 2/(15*pi)
def e2(t):   # second harmonic of sqrt(1 - t sin^2(phi/2)) as a phase integral
    x, w = gl(600); ph = (x+1)*pi/2; return np.array([w@(np.sqrt(1-s*np.sin(ph/2)**2)*np.cos(2*ph)) for s in np.atleast_1d(t)])*-1
def e2m(t, g=0., q=1.):   # the same as an integral over imaginary frequency: smearing g, ratio q of the gaps, unit sqrt(D1 D2)
    x, w = gl(300); th = (x+1)*pi/4; om = np.tan(th)+g; w = w*pi/4/np.cos(th)**2; s1, s2 = np.sqrt(om**2+q), np.sqrt(om**2+1/q); t = np.asarray(t)[:, None]; y = t/(s1*s2)/(2-t+t*om**2/(s1*s2)); return ((y/(1+np.sqrt(1-y*y)))**2)@w/pi
def amp(e, D, g):   # Andreev amplitude of a lead with gap D, energy e + i g
    z = (e+1j*g)/D; s = np.sqrt(z*z-1+0j); a = np.where(abs(z-s) <= abs(z+s), z-s, z+s)
    if g == 0: x = np.clip(e/D, -1, 1); a = np.where(abs(e) < D, x-1j*np.sqrt(1-x*x), a)
    return a
def half(t, v, D1, D2, g, Ts, N=5, K=0):   # electrons and holes that arrive from lead 1 with energy below zero; weak channels need more nodes
    K = K or (64 if t < .1 else 24)
    M = 2*N+1; m = np.arange(-N, N+1); k = np.arange(M); eL, hL, eR, hR = 4*k, 4*k+1, 4*k+2, 4*k+3; T, R = np.sqrt(t), np.sqrt(1-t); top = 0. if g else -D1; E0 = max(9., D1+2*v)
    br = [-E0, -D1, top]+[e for n in range(-2*N-2, 2*N+3) for s in (1, -1) for e in [s*(D2 if n % 2 else D1)-n*v] if -E0 < e < top]; br = np.unique(np.round(br, 12)); x, w = gl(K); th = (x+1)*pi/4; E, W = [], []
    for a, b in zip(br[:-1], br[1:]):
        if b-a > 1e-9: E.append(a+(b-a)*np.sin(th)**2); W.append(w*pi/4*(b-a)*np.sin(2*th))
    x, w = gl(24); y = (x+1)/2; E = np.concatenate(E+[-E0/y]); W = np.concatenate(W+[w/2*E0/y**2]); S = np.zeros((4*M, 4*M)); J = np.zeros(E.size)
    S[eL, eL] = S[hL, hL] = R; S[eR, eR] = S[hR, hR] = -R; S[eL, eR] = S[eR, eL] = T; S[hL[1:], hR[:-1]] = S[hR[:-1], hL[1:]] = T
    for q in range(0, E.size, 64):
        en = E[q:q+64, None]; aL, aR = amp(en+2*m*v, D1, g), amp(en+(2*m+1)*v, D2, g); A = np.zeros((en.size, 4*M, 4*M), complex); src = np.zeros((en.size, 4*M, 2), complex)
        for i, j, a in ((eL, hL, aL), (hL, eL, aL), (eR, hR, aR), (hR, eR, aR)): A[:, i, :] = a[:, :, None]*S[j]
        src[:, 4*N, 0] = src[:, 4*N+1, 1] = np.sqrt(np.clip(1-abs(aL[:, N])**2, 0, None)); X = np.linalg.solve(np.eye(4*M)-A, src); O = abs(S@X)**2; X = abs(X)**2; J[q:q+64] = (X[:, eL]-O[:, eL]+O[:, hL]-X[:, hL]).sum((1, 2))
    return np.array([(J*W*(np.tanh(-E/2/T_) if T_ else 1.)).sum() for T_ in Ts])
def cur(t, v, D1=1., D2=1., g=0., Ts=(0,)): a = half(t, v, D1, D2, g, Ts); return v*t+(a+(a if D1 == D2 else half(t, v, D2, D1, g, Ts)))/2
ts = np.concatenate([[.01, .02, .03, .045, .06, .08], np.arange(.1, .99, .025), [.985, .995, 1.]]); E = e2(ts); S_ = 2*ts**2/(2-ts)**2
say(abs(E/e2m(ts)-1).max() < 1e-6, 'second harmonic: phase integral against the integral over imaginary frequency')
say(.0277 < (E/S_).min() and (E/S_).max() < KP*(1+1e-9), 'one electrode normal: |E_2|/(Delta (h/2e^2) G_A) from %.5f to %.5f' % ((E/S_).min(), (E/S_).max()))
o = json.load(open(sys.argv[1])); tt = np.array(o['t']); s = tt >= .01; z = []
for v in ('1.1', '1.2', '1.5'): z.append(abs(np.array([cur(t, float(v))[0] for t in tt[s]])/(e2(tt[s])/np.array(o['1_'+v][0])[s])-1).max())
say(max(z) < 1e-3, 'currents of transport_check.py at 1.1, 1.2, 1.5 Delta/e, %d transmissions: largest relative difference %s' % (s.sum(), ' '.join('%.1e' % q for q in z)))
Ts = (0, .05, .1, .2); I = {v: np.array([cur(t, v, Ts=Ts) for t in ts]) for v in (.85, 1.1, 1.2, 1.5)}
for v, a, b, c, d in ((1.1, .0129, .0240, 1.75, 2.21), (1.2, .0120, .0233, 1.82, 2.39), (1.5, .0090, .0214, 1.98, 3.26)):
    l, k = E/I[v][:, 0], I[v][:, 0]/S_; say(l.min() > a and l.max() < b and k.min() > c and k.max() < d, 'window at %.1f Delta/e: %.4f to %.4f and %.3f to %.3f' % (v, l.min(), l.max(), k.min(), k.max()))
def hull(p, l, q): a, b = p[:, None], p[None]; ok = (a <= q) & (b >= q) & (b > a+1e-12); y = l[:, None]+(l[None]-l[:, None])*(q-a)/np.where(ok, b-a, 1); return y[ok].min(), y[ok].max()
QS = (.01, .03, .05, .1, .2, .4, .6, .8); LO, HI = (.0145, .0140, .0136, .0129, .0122, .0118, .0124, .0154), (.0152, .0154, .0156, .0161, .0170, .0188, .0207, .0225)
for q in (1., .87, .8):
    D = np.sqrt(q); a, b = [I[v][:, 0] if q == 1 else np.array([cur(t, v, 1/D, D)[0] for t in ts]) for v in (.85, 1.2)]; e = e2m(ts, 0, q); w = ts[0]*ts[1]/(ts[1]-ts[0])*(b[0]/ts[0]**3-b[1]/ts[1]**3)
    r = [hull(np.append(0, a/b), np.append(1/64/w, e/b), x) for x in QS]; say(all(x[0] > y and x[1] < u for x, y, u in zip(r, LO, HI)), 'table for two voltages, gap ratio %.2f: %s' % (q, ' '.join('%.2f:%.4f-%.4f' % ((x,)+y) for x, y in zip(QS, r)))); c = (e/(.0152*b+.0093*a)).max(); say(c < 1, 'ceiling from two currents, gap ratio %.2f: %.4f of it' % (q, c))
z = [(E/(.0152*I[1.2][:, k]+.0093*I[.85][:, k])).max() for k in range(4)]; say(max(z) < 1, 'ceiling from two currents at kT = 0, .05, .1, .2 Delta: %s of it' % ' '.join('%.4f' % q for q in z))
for g in (.01, .05):
    a, b = [np.array([cur(t, v, g=g)[0] for t in ts]) for v in (.85, 1.2)]; c = .0152*b+.0093*a; A = (np.sqrt(1+g*g)-g)**2; R = 1-ts; G = 1+(ts**2*A-R*(1+A)**2)/(1+R*A)**2; e = e2m(ts, g)
    say((e/c).max() < 1 and (e/(KP*G)).max() < 1, 'smeared gap, half-width %.2f Delta: %.4f and %.4f of the ceilings (recipe A, B)' % (g, (e/c).max(), (e/(KP*G)).max())); say((E/c).max() > 1, 'control: the harmonic without smearing is %.4f of ceiling A with smearing; current at 1.2 Delta/e of an open channel changes by the factor %.3f' % ((E/c).max(), b[-1]/I[1.2][-1, 0]))
m = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(2**20 if sys.platform == 'darwin' else 2**10); print('     peak memory %d MB' % m); print('RESULT scattering_check ' + ('PASSED' if not bad else 'FAILED')); sys.exit(1 if bad else 0)
