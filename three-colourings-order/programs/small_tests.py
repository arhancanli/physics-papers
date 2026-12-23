# Tests of the lemmas in small systems and at sample points (floating point; not part of the proof).
import sys, itertools, numpy as np
from math import sqrt, exp, log, pi, cosh
rng = np.random.default_rng(7); bad = 0
def say(name, ok, text):
    global bad; bad += not ok; print('%-34s %s : %s' % (name, 'ok   ' if ok else 'WRONG', text))
V = np.array([[1, 0], [-.5, sqrt(3)/2], [-.5, -sqrt(3)/2]]); f = V[:, 0]; one = np.ones(3)
def gauss(K):
    d = V[:, None]-V[None]; return lambda h: np.exp(-(K/3)*((d[..., 0]-h)**2+d[..., 1]**2))
def sharp(K):
    v = exp(K)-1; w, U = np.linalg.eigh(np.ones((3, 3))+v*np.eye(3)); r = U@np.diag(np.sqrt(w))@U.T; ri = np.linalg.inv(r)
    X = ri@(np.outer(f, one)-np.outer(one, f))@ri; wx, Y = np.linalg.eig(X); Yi = np.linalg.inv(Y)
    return lambda h: r@(Y@np.diag(np.exp(h*wx))@Yi).real@r

# 1. the torus Z^3/<2(1,-1,0), 2(1,1,0), (0,0,2)>: 16 sites; layers d = x1-x2 mod 4; the planes d = k and d = k+2 are fixed by the reflection at k
red = lambda x: ((x[0]-x[1]) % 4, (x[0]+x[1]) % 4, x[2] % 2)
rep = {}
for x in itertools.product(range(4), range(4), range(2)): rep.setdefault(red(x), x)
pts = sorted(rep); ix = {p: i for i, p in enumerate(pts)}; n = len(pts)
add = lambda x, v: tuple(a+b for a, b in zip(x, v))
vec = [(1, -1, 0), (1, 1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
bonds = [(ix[p], ix[red(add(rep[p], v))], v, p) for v in vec for p in pts]; index = {(p, v): b for b, (_, _, v, p) in enumerate(bonds)}
nn = [(ix[p], ix[red(add(rep[p], v))]) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1)) for p in pts]
C = np.zeros((1, 0), np.int8)
for i in range(n):
    C = np.concatenate([np.concatenate([C, np.full((len(C), 1), c, np.int8)], 1) for c in range(3)])
    for a, b in nn:
        if max(a, b) == i: C = C[C[:, a] != C[:, b]]
def Z(k, h):
    W = np.ones(len(C))
    for t, (i, j, _, _) in enumerate(bonds): W *= k(h[t])[C[:, i], C[:, j]]
    return W.sum()
def mirror(k, h, side):                                    # field h^L (side = -1) or h^R (side = +1) of Lemma 2.3
    out = np.zeros(len(bonds))
    th = lambda x: (x[1]+k, x[0]-k, x[2])
    for t, (i, j, v, p) in enumerate(bonds):
        x = rep[p]; y = add(x, v); dx, dy = [(side*(z[0]-z[1]-k)) % 4 for z in (x, y)]
        if {dx, dy} == {1, 3}: continue                    # crosses one of the two planes: field zero
        inside = all(z in (0, 1, 2) for z in (dx, dy))
        if inside: out[t] = h[t]; continue
        x2, y2 = th(x), th(y); w = tuple(b-a for a, b in zip(x2, y2)); s = 1
        if w not in vec: x2, y2 = y2, x2; w = tuple(-a for a in w); s = -1
        out[t] = s*h[index[(red(x2), w)]]
    return out
for name, k, sc in (('Gaussian', gauss(1/8), (.3, 2.)), ('sharp', sharp(1/8), (.01, .04))):
    worst = -9
    for t in range(60):
        h = rng.normal(size=len(bonds))*sc[t % 2] if t % 3 else rng.choice([-1, 1], len(bonds))*sc[t % 2]
        if name == 'sharp': h = np.clip(h, -.05, .05)
        for q in (0, 1): worst = max(worst, 2*log(Z(k, h))-log(Z(k, mirror(q, h, -1)))-log(Z(k, mirror(q, h, 1))))
    say('reflection, '+name, worst <= 1e-9, '%d colourings, 120 cases, largest ln Z(h)^2/(Z(hL)Z(hR)) = %.2e, must be <= 0' % (len(C), worst))
    Z0 = Z(k, np.zeros(len(bonds))); worst = -9
    for t in range(40):                                    # fields on (1,-1,0) and (1,1,0) only: for both classes this torus has fixed planes
        h = np.zeros(len(bonds)); h[:32] = np.clip(rng.normal(size=32), -1, 1)*sc[t % 2]; worst = max(worst, log(Z(k, h)/Z0))
    say('domination, '+name, worst <= 1e-9, 'largest ln Z(h)/Z(0) = %.2e, must be <= 0' % worst)
k = gauss(-1.0); worst = -9
for t in range(60):
    h = rng.normal(size=len(bonds))*.5; worst = max(worst, 2*log(Z(k, h))-log(Z(k, mirror(0, h, -1)))-log(Z(k, mirror(0, h, 1))))
say('control: K = -1 violates it', worst > 0, 'largest value %.2e, must be > 0' % worst)

# 2. second-order constants D of Proposition 2.1 against numerical second derivatives
worst = 0
for K in (.115, .125, .5, 2.):
    for e in (.4, .72, .95):
        v = exp(K)-1; M = np.where(np.eye(3) > 0, e/3, (1-e)/6)                 # law of a pair with P(equal) = e and colour symmetry
        for name, k, kap, D in (('g', gauss(K), 2*K/3, 1.5/K), ('s', sharp(K), 1., 1.5*(1-e)+1.5/v*((1-e)+e/(1+v))+3/(3+v)*(-(1-e)/4+e/(2*(1+v))))):
            t = 1e-3; c = (k(t)+k(-t)-2*k(0))/t**2/k(0); a = f[:, None]-f[None]
            first = np.abs((k(t)-k(-t))/(2*t)/k(0)-kap*a).max(); worst = max(worst, first, abs((M*(a**2-c/kap**2)).sum()/D-1))
say('constants D', worst < 1e-4, 'largest relative deviation %.1e' % worst)

# 3. Lemma 5.1: F falls in every q_i; closed inner integral; J by an independent rule
q = np.sort(rng.random((200000, 2, 3))*pi, axis=1); F = lambda q: (3+np.cos(q).sum(-1))/(12-4*(np.cos(q[..., 0])*np.cos(q[..., 1])+np.cos(q[..., 1])*np.cos(q[..., 2])+np.cos(q[..., 2])*np.cos(q[..., 0])))/3-.1
gap = (F(q[:, 0])-F(q[:, 1])).min(); say('F is monotone', gap >= -1e-12, 'smallest F(q)-F(q\') for q <= q\': %.2e' % gap)
m = 240; t = (np.arange(m)+.5)/m; w = 2*t/m; y = np.cos(pi*t*t); Jm = lambda c0, b=y[:, None], c=y[None]: sum(wa*np.einsum('j,k,jk', w, w, np.maximum(0, (3+a+b+c)/(12-4*(a*b+b*c+c*a))/3-c0)) for wa, a in zip(w, y))    # slice by slice, to save memory
J = Jm(.1); say('J(1/10), midpoint rule', .0395 < J < .0403, '%.5f' % J)
d = .01; g = (np.arange(400)+.5)/400; r = d*g; tt = pi*g**2; bb, cc = np.cos(r)[:, None], np.cos(r)[None]
s = sum(((3+aa+bb+cc)/(12-4*(aa*bb+bb*cc+cc*aa))/3).sum()*2*pi*ga/400 for ga, aa in zip(g, np.cos(tt)))*(d/400)**2/pi**3; say('column bound (Lemma 5.1 (2))', s < d/9/(1-d*d/2), '%.6f <= %.6f' % (s, d/9))

# 4. Section 6: influence of one of 12 neighbours, all neighbourhoods
worst = 0
for K in np.arange(.02, .5, .02):
    for a in range(12):
        for b in range(12-a):
            m = np.array([a, b, 11-a-b]); p = np.exp(K*(m+[1, 0, 0])); p2 = np.exp(K*(m+[0, 1, 0])); worst = max(worst, abs(p/p.sum()-p2/p2.sum()).sum()/2/(K/2))
say('influence <= K/2', worst <= 1, 'largest influence/(K/2) = %.4f' % worst)

# 5. ideal states: a = 9/16 and 3/4
say('ideal states', True, 'a = |V1-(V2+V3)/2|^2/4 = %.4f, a = |V1-V2|^2/4 = %.4f' % (((V[0]-(V[1]+V[2])/2)**2).sum()/4, ((V[0]-V[1])**2).sum()/4))

# 6. Section 7: where the final inequality stops (estimates; best multiplier c on a grid)
cs = np.arange(.08, .1401, .0025); Js = [Jm(c0) for c0 in cs]
def atom(K, eta):
    v = exp(K)-1; D = 1.5*(1-eta)+1.5/v*((1-eta)+eta/(1+v))+3/(3+v)*(-(1-eta)/4+eta/(2*(1+v))); return max(.75-9*c0*(1-eta)-D*J0 for c0, J0 in zip(cs, Js))
def stop(f):
    lo, hi = .05, .125
    for _ in range(40): mid = (lo+hi)/2; lo, hi = (lo, mid) if f(mid) > 0 else (mid, hi)
    return hi
ent = lambda P: lambda K: atom(K, (log(2)/2+4.5*K+3*log(cosh(K/2))-P)/(6*K))
r = [stop(ent(log(420.4771)/16)), stop(ent(log(1.44706813))), stop(lambda K: atom(K, .76))]
say('range of the method', .11 < r[0] < .115, 'positive down to K = %.4f (own entropy bound), %.4f (entropy bound of Hernandez), %.4f (eta = 0.76)' % tuple(r))
print('RESULT small tests: %s' % ('all passed' if bad == 0 else '%d WRONG' % bad)); sys.exit(bad > 0)
