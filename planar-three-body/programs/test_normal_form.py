"""Test against the motion itself (floating point, proves nothing): the family F(theta,I)=e^{i theta4} sum Phi_n(psi) I^n against test_integrate.cpp, which integrates the three bodies.

usage: python test_normal_form.py prep DIR family.bin     cropped arrays in double precision
       python test_normal_form.py init DIR                starts on the torus, 1 km and 1000 km off (with matching velocities)
       python test_normal_form.py init4 DIR               starts F(theta0, s (.3,1,-.7,.4)), s = 3e-7, 1e-6, 3e-6
       test_integrate DIR/init_X.txt 3.27 28 > DIR/out_X.txt   for X = 0, 1, 1000, s3e-07, s1e-06, s3e-06
       python test_normal_form.py cmp DIR 0,1,1000        prediction with constant I and linear angles against the integration
       python test_normal_form.py cmp4 DIR                order test: the drift of I must grow like s^4"""
import sys, numpy as np, mpmath as mp, resource
mp.mp.dps = 40
D = sys.argv[2]
if sys.argv[1] == 'prep':
    f = open(sys.argv[3], 'rb')
    rd = lambda n: [int.from_bytes(f.read(16), 'little', signed=True) for _ in range(n)]
    FB = []
    MO = []
    CROP = [(94, 50, 26), (48, 28, 16), (36, 20, 12), (26, 15, 10)]
    for d in range(4):
        q = rd(4)
        FB.append(q[:3])
        MO.append(np.array(rd(4 * q[3])).reshape(-1, 4))
    TH = [np.array([[x * 2.0 ** (15 * d - 112) for x in rd(4)] for _ in MO[d]]).T for d in range(4)]
    mu = rd(2)
    mm = rd(2)
    un = [int(np.where((MO[1] == np.eye(4, dtype=int)[j]).all(1))[0][0]) for j in range(4)]
    o = {'head': np.array(list(TH[0][:, 0]) + [mm[0] * 2.0 ** (-120), mm[1] * 2.0 ** (-120), mu[0] / mm[0]]), 'Tb': TH[1][:, un], 'Th2': TH[2], 'Th3': TH[3]}
    for d in range(4):
        sh = [2 * b + 1 for b in FB[d]]
        C = CROP[d]
        A = np.zeros((len(MO[d]), 4) + tuple((2 * c + 1 for c in C)))
        for q in range(len(MO[d])):
            for c in range(4):
                r = np.frombuffer(f.read(16 * int(np.prod(sh))), np.uint64).reshape(-1, 2)
                A[q, c] = ((r[:, 1].astype(np.int64).astype(float) * 2.0 ** 64 + r[:, 0].astype(float)) * 2.0 ** (15 * d - 120)).reshape(sh)[tuple((slice(b - x, b + x + 1) for b, x in zip(FB[d], C)))]
        o['F%d' % d] = A
        o['mon%d' % d] = MO[d]
    np.savez(D + '/small.npz', **o)
    print('RESULT prep')
    sys.exit()
# km per length unit
z = np.load(D + '/small.npz')
hd = z['head']
m = hd[4:6]
MU = hd[6]
AU = mp.mpf('149597870.7')
n2 = mp.mpf('0.03395880413')
LEN = n2 ** (-mp.mpf(2) / 3)
KM = float(AU * LEN)
# Gaussian year in s; velocity unit in au/(yr/2pi)
YRS = 365.2568983 * 86400
VU = float(LEN * n2)
# one au/(yr/2pi) in mm/s
MMS = float(AU) * 1000000.0 / (YRS / (2 * np.pi))
F = [z['F%d' % d] for d in range(4)]
mon = [z['mon%d' % d] for d in range(4)]
e1 = [int(np.where((mon[1] == np.eye(4, dtype=int)[j]).all(1))[0][0]) for j in range(4)]
# values (monomial, component) at angle ps; w = axis of a derivative weight (then without the factor i)
def ev(d, ps, w=None):
    A = F[d]
    X = A
    for ax in (2, 1, 0):
        n = X.shape[-1] if ax == 2 else A.shape[2 + ax]
        K = n // 2
        k = np.arange(-K, K + 1)
        e = np.exp(1j * ps[ax] * k) * (k if w == ax else 1)
        if ax == 2:
            X = (A.reshape(-1, n) @ e.real + 1j * (A.reshape(-1, n) @ e.imag)).reshape(A.shape[:-1])
        else:
            X = X @ e
    return X * np.array([1, 1, 1j, 1j])
om = lambda a, b: sum((m[j] * (np.conj(a[j]) * b[2 + j] - np.conj(a[2 + j]) * b[j]).real for j in (0, 1)))
def pi(ps):
    k = ev(0, ps)[0]
    L = [1j * ev(0, ps, w)[0] for w in range(3)] + [1j * k]
    N = ev(1, ps)
    N = [N[e1[j]] for j in range(4)]
    return (k, L, N)
P = lambda LN, d: np.array([-om(LN[2][i], d) for i in range(4)] + [om(LN[1][i], d) for i in range(4)])
def Fm(th, I, deg=3):
    s = ev(0, th[:3])[0].copy()
    for d in range(1, deg + 1):
        s += np.prod(I[None, :] ** mon[d], 1) @ ev(d, th[:3])
    return s * np.exp(1j * th[3])
# (theta,I) with F(theta,I)=x by the approximate inverse Pi of the paper
def inv(x, th, I, deg=3, it=6):
    LN = pi(th[:3])
    for q in range(it):
        s = P(LN, np.exp(-1j * th[3]) * (x - Fm(th, I, deg)))
        th = th + s[:4]
        I = I + s[4:]
        if q in (1, 3):
            LN = pi(th[:3])
        if abs(s[4:]).max() < 1e-16 and abs(s[:4]).max() < 1e-13:
            break
    return (th, I, abs(s[4:]).max())
# in units n2
def Theta(I, deg=3):
    t = hd[:4].astype(float).copy() * 0
    if deg >= 1:
        t += z['Tb'] @ I
    for d in (2, 3):
        if deg >= d:
            t += z['Th%d' % d] @ np.prod(I[None, :] ** mon[d], 1)
    return t
TH0 = np.array([0.3, 1.1, 2.0, 0.7])
if sys.argv[1] == 'init':
    rng = np.random.default_rng(5)
    ph = np.exp(1j * rng.uniform(0, 2 * np.pi, 4))
    k = ev(0, TH0[:3])[0] * np.exp(1j * TH0[3])
    YO = [0, 10, 100, 1000, 5000, 10000, 15000, 20000, 30000, 40000, 50000, 60000, 70000, 80000, 90000, 100000]
    print('KM per unit %.6f, 1 au/(yr/2pi) = %.6f mm/s, unit of velocity %.6f mm/s' % (KM, MMS, VU * MMS))
    LN = pi(TH0[:3])
    for i in range(4):
        print('  check at the point: omega(L_%d,N_j)' % (i + 1), ['%.6f' % om(LN[1][i], LN[2][j]) for j in range(4)])
    for nm, D0 in (('0', 0), ('1', 1), ('1000', 1000)):
        d = D0 * np.array([1 / KM, 1 / KM, 0.0167 / (VU * MMS), 0.0067 / (VU * MMS)]) * ph
        x = k + d
        X = x[:2] * float(LEN)
        V = x[2:] * VU
        mu = m * MU
        v0 = -(mu[0] * V[0] + mu[1] * V[1])
        q0 = -(mu[0] * X[0] + mu[1] * X[1]) / (1 + mu.sum())
        Q = [q0, q0 + X[0], q0 + X[1]]
        Vv = [v0, V[0], V[1]]
        L = [float(m[0]), float(m[1]), float(MU)] + [c for q in Q for c in (q.real, q.imag)] + [c for q in Vv for c in (q.real, q.imag)] + [float(len(YO))] + [float(y) for y in YO]
        open(D + '/init_%s.txt' % nm, 'w').write('\n'.join((float(q).hex() for q in L)) + '\n')
        # the start as the integrator sees it, for the comparison
    print('RESULT init')
    sys.exit()
DIR = np.array([0.3, 1, -0.7, 0.4])
SS = [3e-07, 1e-06, 3e-06]
mu = m * MU
if sys.argv[1] == 'init4':
    YO = [0, 7, 31, 130, 411, 1000, 2300, 4100, 7000, 11000, 16000, 20000, 25000, 30000]
    for s in SS:
        x = Fm(TH0.copy(), s * DIR)
        X = x[:2] * float(LEN)
        V = x[2:] * VU
        v0 = -(mu[0] * V[0] + mu[1] * V[1])
        q0 = -(mu[0] * X[0] + mu[1] * X[1]) / (1 + mu.sum())
        Q = [q0, q0 + X[0], q0 + X[1]]
        Vv = [v0, V[0], V[1]]
        L = [float(m[0]), float(m[1]), float(MU)] + [c for q in Q for c in (q.real, q.imag)] + [c for q in Vv for c in (q.real, q.imag)] + [float(len(YO))] + [float(y) for y in YO]
        open(D + '/init_s%g.txt' % s, 'w').write('\n'.join((float(q).hex() for q in L)) + '\n')
        print('s %g start is %.4g, %.4g km from the torus point' % (s, *abs(x - Fm(TH0.copy(), 0 * DIR))[:2] * KM))
    print('RESULT init4')
    sys.exit()
if sys.argv[1] == 'cmp4':
    old = None
    for s in SS:
        rows = [l.split() for l in open(D + '/out_s%g.txt' % s) if l.startswith('T')]
        I0 = s * DIR
        Th = Theta(I0)
        w = [0, 0, 0]
        for r in rows:
            ty = float.fromhex(r[1])
            c = [float.fromhex(q) for q in r[2:10]]
            x = np.array([complex(c[0], c[1]) / float(LEN), complex(c[2], c[3]) / float(LEN), complex(c[4], c[5]) / VU, complex(c[6], c[7]) / VU])
            tau = 2 * mp.pi * mp.mpf(ty) * n2
            prd = TH0 + np.array([float(mp.fmod(tau * mp.mpf(float(hd[l])), 2 * mp.pi)) for l in range(4)]) + Th * float(tau)
            th, I, res = inv(x, prd, I0, it=5)
            d = abs(x[:2] - Fm(prd, I0)[:2]) * KM
            w = [max(w[0], abs(I - I0).max()), max(w[1], abs(th - prd).max()), max(w[2], d.max())]
        print('s %.0e: over 3e4 yr max|I(t)-I0| %.2e  max|theta-predicted| %.2e  max distance to the prediction %.3g km' % (s, *w), '' if old is None else '| exponents in s: %.2f %.2f %.2f' % tuple((np.log(w[k] / old[1][k]) / np.log(s / old[0]) for k in range(3))), '| shear Theta(I0)-w: |t dTheta| = %.3g rad' % (abs(Th).max() * float(tau)))
        old = (s, w)
        sys.stdout.flush()
    print('RESULT cmp4')
    sys.exit()
for nm in sys.argv[3].split(','):
    print('== start displaced by %s km (and matching velocities)' % nm)
    rows = [l.split() for l in open(D + '/out_%s.txt' % nm) if l.startswith('T')]
    first = None
    for r in rows:
        ty = float.fromhex(r[1])
        c = [float.fromhex(q) for q in r[2:10]]
        x = np.array([complex(c[0], c[1]) / float(LEN), complex(c[2], c[3]) / float(LEN), complex(c[4], c[5]) / VU, complex(c[6], c[7]) / VU])
        tau = 2 * mp.pi * mp.mpf(ty) * n2
        if first is None:
            th, I, res = inv(x, TH0.copy(), np.zeros(4), it=9)
            first = (th, I)
            Th = Theta(I)
            print('   I0 =', ' '.join(('%.6e' % q for q in I)), '| Theta(I0)-w = ', ' '.join(('%.3e' % q for q in Th)), '| last step %.0e' % res)
            continue
        base = np.array([float(mp.fmod(tau * mp.mpf(float(hd[l])), 2 * mp.pi)) for l in range(4)])
        prd = first[0] + base + Th * float(tau)
        # predicted point (constant I, linear angles) against the integration
        y = Fm(prd, first[1])
        d1 = abs(x[:2] - y[:2]) * KM
        # distance to the torus at the angle theta(t)
        kt = ev(0, prd[:3])[0] * np.exp(1j * prd[3])
        d2 = abs(x[:2] - kt[:2]) * KM
        # against w t alone (no shear)
        lin = ev(0, (first[0] + base)[:3])[0] * np.exp(1j * (first[0] + base)[3])
        d0 = abs(x[:2] - lin[:2]) * KM
        if nm != '0':
            th, I, res = inv(x, prd, first[1], it=5)
            dI = I - first[1]
            dt = th - prd
        else:
            dI = dt = np.zeros(4)
        print('t=%6d yr | integration minus F(theta0+Theta t,I0): J %.3g S %.3g km | to the torus at the same angle: J %.4g S %.4g km | to K(theta0+w t): J %.3g S %.3g km | max|I(t)-I0| %.1e, |theta-predicted| %.1e | dE/E %s' % (ty, *d1, *d2, *d0, abs(dI).max(), abs(dt).max(), r[10]))
        sys.stdout.flush()
print('RESULT cmp memory %.2f GB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1000000000.0))
