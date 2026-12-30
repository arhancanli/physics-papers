# Tests in ordinary floating point; the proofs do not use them.  usage: python3 -I -B tests.py
# (A) the structure numbers (4.1) against their definition for random fields; (B) the radial lemma of Section 2; (C) a four-component packet on a grid: residual X against its bound, positions and weights.
import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from guard import guard, rss; guard()
import numpy as np, loop1
from jets import T, shapes
bad = []
# ---- (A) unit moment of the electron, hyperfine constant +-1, lengths of order 1; projections Pi_k(x) from numerical diagonalisation, nested differences
rng = np.random.default_rng(5); P = [np.array([[0,1],[1,0]], complex), np.array([[0,-1j],[1j,0]]), np.diag([1.+0j,-1.])]; I2 = np.eye(2); SS = sum(np.kron(q, q) for q in P)/4; Se = np.array([np.kron(q, I2) for q in P]); Sn = np.array([np.kron(I2, q) for q in P])
loop1.mue = 1.0
def unit(): v = rng.normal(size=3); return v/np.linalg.norm(v)
def structure_test():
    A, mun, beta = rng.choice([1., -1.]), rng.choice([.0015, -.0002]), math.exp(rng.uniform(math.log(.1), math.log(8))); c = np.zeros((3, 20))
    for m, e in enumerate(T.E): c[:, m] = unit()*beta/T.fac[m]*(rng.uniform(.3, 1) if m else 1)
    E = np.array(T.E); B = lambda x: c@np.prod(x**E, 1)
    def eig(x): w, U = np.linalg.eigh(A*SS+np.einsum('i,ijk->jk', B(x), Se-mun*Sn)); return w, np.einsum('ik,jk->kij', U, U.conj())
    e = np.eye(3); h = 6e-3; d = lambda f, a, x: (8*(f(x+h*e[a])-f(x-h*e[a]))-(f(x+2*h*e[a])-f(x-2*h*e[a])))/(12*h)
    def Gam(a, hat):
        def f(x):
            w, Q = eig(x); dQ = d(lambda y: eig(y)[1], a, x); r = 0
            for k in range(4):
                for l in range(4):
                    if k != l: t = Q[k]@dQ[l]@Q[l]; r = r+(0 if hat and np.linalg.norm(t) < 1e-7 else t/(w[k]-w[l]) if hat else t)
            return r
        return f
    def D(F, b):
        def f(x): Q = eig(x)[1]; X = d(F, b, x); return X-sum(q@X@q for q in Q)
        return f
    x0 = np.zeros(3); a, b, g = rng.integers(0, 3, 3); s = shapes(c[:, :, None]); ge = {q: s[q]*10.0**(-3*(len(q) and int(q[1]))) for q in ('r1', 'r2', 'r3', 's1', 's2', 's3')}; at = dict(A=A, mun=mun, d=0.0); be = np.array([beta]); S = loop1.structure(ge, loop1.spin(at, be, be)); op = lambda M: np.linalg.norm(M, 2)
    G, H = Gam(a, False), Gam(a, True); return [op(G(x0))/S['G1'][a], op(D(G, b)(x0))/S['G2'][a, b], op(D(D(G, b), g)(x0))/S['G3'][a, b, g], op(H(x0))/S['h1'][a], op(D(H, b)(x0))/S['h2'][a, b], op(D(D(H, b), g)(x0))/S['h3'][a, b, g]]
w = np.max([structure_test() for _ in range(400)], axis=0); print('(A) 400 random fields, largest value/bound: Gamma %.3f, D Gamma %.3f, DD Gamma %.3f, Gamma^ %.3f, D Gamma^ %.3f, DD Gamma^ %.3f' % tuple(w)); bad += [w.max() > 1.0005]
# ---- (B) hydrogen ground state u = exp(-r)/sqrt(pi), reduced resolvent S_0
r = np.linspace(1e-4, 45, 9001); dr = r[1]-r[0]; u = np.exp(-r); it = lambda f: float(np.trapezoid(4*r*r*f, r)); N2 = lambda f: math.sqrt(it(f*f))
print('(B) <r^2|e x B|^2/8> = %.6f B^2 (paper 1/4), <r^4(1+r/2)^2> = %.4f (paper 180), ||S_0 r_i u||^2 = %.5f (paper 5.375)' % (it(r*r*u*u)*2/3/8, it(r**4*(1+r/2)**2*u*u), it(r*r*(1+r/2)**2*u*u)/3))
def solve(l, f):
    if l == 0: f = f-it(f*u)*u
    a, b, d = -.5/dr**2, 1/dr**2+l*(l+1)/(2*r*r)-1/r+.5+(1e-7 if l == 0 else 0), r*f; cp, dp = np.zeros(r.size), np.zeros(r.size); cp[0], dp[0] = a/b[0], d[0]/b[0]
    for i in range(1, r.size): q = b[i]-a*cp[i-1]; cp[i] = a/q; dp[i] = (d[i]-a*dp[i-1])/q
    w = np.zeros(r.size); w[-1] = dp[-1]
    for i in range(r.size-2, -1, -1): w[i] = dp[i]-cp[i]*w[i+1]
    g = w/r; return g-it(g*u)*u if l == 0 else g
for l, f, nm in ((1, r*u, 'r_i u'), (0, r*r*u, 'r^2 u'), (2, r*r*u, 'r^2 Y_2 u'), (1, r**3*u, 'r^3 Y_1 u')):
    g = solve(l, f); gp = np.gradient(g, r); n = [N2(r**k*g) for k in range(4)]; m = [math.sqrt(it(r**(2*k)*(gp**2+l*(l+1)*g*g/r**2))) for k in range(3)]; bn, bm = loop1.smooth([N2(r**k*f) for k in range(4)]); q = [x/y for x, y in zip(n+m, bn+bm)]; bad += [max(q) > 1]
    print('    S_0 of %-10s value/bound of (2.5): %s%s' % (nm, ' '.join('%.3f' % x for x in q), '   largest error of S_0 r_i u = r_i(1+r/2)u: %.1e' % np.max(abs(g-r*(1+r/2)*u)) if nm == 'r_i u' else ''))
# ---- (C) hbar = M = 1, planar field B = (-g x, 0, B0+g z), split-step Fourier; energies ascending = levels 3 or 4 first
N, Lb = 256, 32.0; x = (np.arange(N)-N//2)*(2*Lb/N); X, Z = np.meshgrid(x, x, indexing='ij'); k = 2*np.pi*np.fft.fftfreq(N, 2*Lb/N); KX, KZ = np.meshgrid(k, k, indexing='ij'); dA = (2*Lb/N)**2; A, mun, B0, g = 50.0, -.002, 70.0, 1.1
MX, MZ = (Se[0]-mun*Sn[0]).real, (Se[2]-mun*Sn[2]).real; W = A*SS.real; V = W-g*X[..., None, None]*MX+(B0+g*Z)[..., None, None]*MZ; E, U = np.linalg.eigh(V); W0 = U[N//2, N//2]
for j in range(4): U[..., j] *= np.sign(np.einsum('xzi,i->xz', U[..., j], W0[:, j]))[..., None]
UT = np.swapaxes(U, -1, -2); D = E[..., :, None]-E[..., None, :]; gi = np.divide(1., D, out=np.zeros_like(D), where=~np.eye(4, dtype=bool)); Gam = [-(UT@d@U)*gi for d in (-g*MX, g*MZ)]; Gh = [q*gi for q in Gam]; ap = lambda M, f: np.einsum('xzij,xzj->xzi', M, f)
v = lambda f, a: -1j*np.fft.ifft2(1j*(KX if a == 0 else KZ)[..., None]*np.fft.fft2(f, axes=(0, 1)), axes=(0, 1)); ip = lambda a, b: np.vdot(a, b)*dA; nr = lambda a: math.sqrt(ip(a, a).real)
S = lambda f: -1j*sum(ap(Gh[a], v(f, a)) for a in (0, 1)); Had = lambda f: .5*sum(v(v(f, a), a) for a in (0, 1))+E*f; Pf = lambda f, a: v(f, a)-1j*ap(Gam[a], f); Hf = lambda f: .5*sum(Pf(Pf(f, a), a) for a in (0, 1))+E*f
pw = 1.0; v0 = np.array([.6, .4]); s0 = np.array([.6, .3+.2j, .5, .4-.3j]); s0 = s0/np.linalg.norm(s0); env = np.exp(-(X**2+Z**2)/(4*pw**2)+1j*(v0[0]*X+v0[1]*Z)); env /= math.sqrt((abs(env)**2).sum()*dA); f0 = env[..., None]*np.einsum('xzji,j->xzi', U, s0)
R = Hf(f0)-Had(f0); Xp = R-(Had(S(f0))-S(Had(f0)))
rr = 6*pw; q = np.linspace(-rr, rr, 25); QX, QZ = np.meshgrid(q, q, indexing='ij'); in_ = QX**2+QZ**2 <= rr*rr; c = np.zeros((3, 20, int(in_.sum()))); c[0, 0], c[2, 0] = -g*QX[in_], B0+g*QZ[in_]; c[0, T.I[1, 0, 0]] = -g; c[2, T.I[0, 0, 1]] = g; s = shapes(c)
ge = {n: s[n]*10.0**(-3*int(n[1])) for n in ('r1', 'r2', 'r3', 's1', 's2', 's3')}; St = loop1.structure(ge, loop1.spin(dict(A=A, mun=mun, d=0.), s['b'], s['b'])); G1, G2, h1, h2, h3, r1, r2, s1 = [St[n] for n in ('G1', 'G2', 'h1', 'h2', 'h3', 'r1', 'r2', 's1')]
qv = np.array([math.hypot(v0[0], .5/pw), 0, math.hypot(v0[1], .5/pw)])*1.0; qq = [3**.25*.5/pw+abs(v0[0]), 0, 3**.25*.5/pw+abs(v0[1])]; q2 = np.outer(qq, qq); Va = np.array(qq)+G1*np.array([1, 0, 1]); VV = q2+np.outer(G1, qq)+np.outer(qq, G1)+G2.T+3*np.outer(G1, G1); om = np.outer(r1, r1); a3 = range(3)
bx = .5*(2*G1@G1+np.trace(G2))+float(h1@s1)*(1+abs(mun))+float((h2*VV).sum())+sum(h1[a]*om[b, a]*Va[b] for a in a3 for b in a3 if a != b)+.5*float(np.einsum('abb->a', h3)@Va)+.5*sum(2*h2[a, b]*om[a, b]+h1[a]*(r2[b, b]*r1[a]+r1[b]*r2[a, b]) for a in a3 for b in a3); bs = float(h1@Va)
print('(C) ||O psi|| = %.2e; ||X psi|| = %.2e, bound (4.4) %.2e; ||S psi|| = %.2e, bound %.2e; Im<psi, X psi> = %.1e (X is symmetric up to small terms)' % (nr(R), nr(Xp), bx, nr(S(f0)), bs, ip(f0, Xp).imag)); bad += [nr(Xp) > bx, nr(S(f0)) > bs]
Tt, dt = 4.0, .004; eV = np.einsum('xzij,xzj,xzkj->xzik', U, np.exp(-.5j*E*dt), U); kin = np.exp(-.5j*(KX**2+KZ**2)*dt)[..., None]; psi = env[..., None]*s0; Xc = np.zeros((4, 2)); Vc = np.tile(v0, (4, 1))
def force(j, p): e = lambda a: np.linalg.eigvalsh(W-g*a[0]*MX+(B0+g*a[1])*MZ)[j]; h = 1e-4; return -np.array([(e(p+[h, 0])-e(p-[h, 0]))/(2*h), (e(p+[0, h])-e(p-[0, h]))/(2*h)])
F = np.array([force(j, Xc[j]) for j in range(4)])
for _ in range(int(round(Tt/dt))): psi = ap(eV, np.fft.ifft2(kin*np.fft.fft2(ap(eV, psi), axes=(0, 1)), axes=(0, 1))); Vc += F*dt/2; Xc += Vc*dt; F = np.array([force(j, Xc[j]) for j in range(4)]); Vc += F*dt/2
pf = np.einsum('xzji,xzj->xzi', U, psi)
for j in range(4):
    p0, p1 = (abs(f0[..., j])**2).sum()*dA, (abs(pf[..., j])**2).sum()*dA; m = [(q*abs(pf[..., j])**2).sum()*dA/p1 for q in (X, Z)]; print('    energy level %d from below: weight %.5f -> %.5f; classical end point (%.3f, %.3f), centre of the packet (%.3f, %.3f)' % (j+1, p0, p1, Xc[j, 0], Xc[j, 1], m[0], m[1])); bad += [abs(p1-p0) > 1e-3, math.hypot(m[0]-Xc[j, 0], m[1]-Xc[j, 1]) > .2]
print('RESULT tests: %s; RSS %.0f MB' % ('FAILED' if any(bad) else 'PASSED', rss(290))); sys.exit(int(any(bad)))
