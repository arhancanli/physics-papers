# Set two (floating point, Monte Carlo): classical limit U -> 0 (b_T = 1, paths constant in imaginary time) in d = 3, torus 8 x 4 x 4.
# Lemma 4.4 (one box and four disjoint boxes, several t, mu) and (4.4) with W = q W_1; also at T above 1.978 J, where both must still hold.
# Control: Lemma 4.4 with half of the thermal cost must fail somewhere. About 230 MB.
import numpy as np, resource
rng = np.random.default_rng(20261224); N, L = 8, 4; V = N*L*L; C = 600; bad = 0; ct = -9
p = [2*np.pi*np.arange(m)/m for m in (N, L, L)]; e = sum(np.meshgrid(*[2-2*np.cos(q) for q in p], indexing='ij')).ravel(); G = (1/np.sort(e)[1:]).sum()/V
par = np.indices((N, L, L)).sum(0) % 2; lam = 4*np.sin(np.pi/L)**2; Gam = lam*V/4
pm = 2*np.pi*np.arange(1, N)/N; S = (np.sin(L*pm/4)/((L/2)*np.sin(pm/2)))**2
print('G %.4f  Gam %.1f' % (G, Gam))
for T in (.3, .6, 1., 1.6, 2.5):
    th = rng.uniform(-.3, .3, (C, N, L, L)); step = min(3., 1.6*np.sqrt(T)); A = []
    for sw in range(1500):
        for c in (0, 1):
            u = np.exp(1j*th); f = sum(np.roll(u, s, a) for a in (1, 2, 3) for s in (1, -1))
            new = th+step*rng.uniform(-1, 1, th.shape); dE = -((np.exp(-1j*new)-u.conj())*f).real
            th = np.where((par == c) & (rng.random(th.shape) < np.exp(np.minimum(0, -dE/T))), new, th)
        if sw >= 300 and sw % 4 == 0: A.append(np.exp(1j*th).mean((2, 3)))
    A = np.concatenate(A); a = (A+np.roll(A, -1, 1))/2; out = []       # layer means; slabs of L/2 = 2 layers
    for boxes in ([0], [0, 2, 4, 6]):
        for t in (.1, .3, .5):
            for mu in (.05, .2, .6):
                v = t*mu*Gam*((1-abs(a[:, boxes])**2)/2/(1+mu)-T*G/(1-t)).sum(1)/T; w = np.exp(v); m = w.mean(); se = w.reshape(-1, C).mean(0).std()/np.sqrt(C)
                bad += m-4*se > 1; out.append(np.log(m)/(t*mu*Gam*len(boxes)/T)); ct = max(ct, out[-1]+.5*T*G/(1-t)-4*se/m/(t*mu*Gam*len(boxes)/T))
    o2 = []
    for q in (.3, .6, .9):
        w = np.exp(q*L*L/2/T*(abs(a-np.roll(a, -1, 1))**2).sum(1)); m = w.mean(); se = w.reshape(-1, C).mean(0).std()/np.sqrt(C); b = np.exp(-np.log1p(-q*S).sum()); bad += m-4*se > b; o2.append(m/b)
    print('T/J %.1f  E|a|^2 %.3f (s = %.3f) | Lemma 4.4: ln E e^v / (t mu Gam #B/T) from %.3f to %.3f (must be <= 0) | (4.4): ratio to bound %s (must be <= 1)' % (T, (abs(a)**2).mean(), 1-2*T*G, min(out), max(out), ' '.join('%.3f' % x for x in o2)), flush=True)
print('control refused' if ct > 0 else 'FAIL control accepted', 'Lemma 4.4 with half of the thermal cost: violated by %.3f' % ct); bad += ct <= 0
print('RESULT', 'PASS' if not bad else 'FAIL %d' % bad, 'MB %.0f' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
