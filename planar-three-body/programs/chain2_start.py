"""Chain 2, check C12: the same distance as chain1_start.py in ball arithmetic (arb, 300 bits), from the data file torus.npz itself, with another formula for the plane (rotation matrix).

usage: python chain2_start.py DATA_FOLDER start.txt angles.txt"""
import sys, numpy as np
from flint import arb, acb, fmpz, fmpq, ctx, arb_mat, acb_poly
ctx.prec = 300
exact = {}
for line in open(sys.argv[1] + '/constants.txt'):
    t = line.split()
    if t and t[0] in ('m1', 'm2', 'MU'):
        n, d = float.fromhex(t[1]).as_integer_ratio()
        exact[t[0]] = arb(fmpz(n)) / fmpz(d)
mu = [exact['m1'] * exact['MU'], exact['m2'] * exact['MU']]
num = {}
for line in open(sys.argv[2]):
    t = line.split()
    if t and t[0] != '#': num[t[0]] = [arb(x) for x in t[1:]]
GM = num['GM']
R = [num['X1'], num['X2']]
W = [num['V1'], num['V2']]
tot = 1 + mu[0] + mu[1]
# positions and velocities of all three bodies relative to the centre of mass; the angular momentum as the sum over the three bodies
cm = [[(mu[0] * a[0][i] + mu[1] * a[1][i]) / tot for i in range(3)] for a in (R, W)]
pos = [[-c for c in cm[0]]] + [[R[j][i] - cm[0][i] for i in range(3)] for j in (0, 1)]
vel = [[-c for c in cm[1]]] + [[W[j][i] - cm[1][i] for i in range(3)] for j in (0, 1)]
mass = [arb(1), mu[0], mu[1]]
L = [sum(mass[b] * (pos[b][(i + 1) % 3] * vel[b][(i + 2) % 3] - pos[b][(i + 2) % 3] * vel[b][(i + 1) % 3]) for b in range(3)) for i in range(3)]
n = [c / (L[0]**2 + L[1]**2 + L[2]**2).sqrt() for c in L]
# basis of the plane: e1 = (n_z, 0, -n_x)/q, e2 = n x e1
q = (n[0]**2 + n[2]**2).sqrt()
M = arb_mat([[n[2] / q, arb(0), -n[0] / q], [n[1] * (-n[0] / q), (n[2]**2 + n[0]**2) / q, -n[1] * n[2] / q], n])
assert bool(M.det() > 0) and bool(abs(M.det() - 1) < arb('1e-60'))
nu = arb('0.03395880413')
ell = arb('149597870.7') * (nu.log() * (-arb(2) / 3)).exp()
vu = (GM[0] / ell).sqrt()
def plane(v, s):
    w = M * arb_mat([[x] for x in v])
    return acb(w[0, 0], w[1, 0]) / s, w[2, 0]
P = [plane(R[0], ell), plane(R[1], ell), plane(vel[1], vu), plane(vel[2], vu)]
print('orthogonal components left out:', *['%.6g' % float(p[1].mid()) for p in P], '(km, km, km/s, km/s)')
ang = [arb(x) for x in open(sys.argv[3]).read().split()]
z = np.load(sys.argv[1] + '/torus.npz')
B = (94, 50, 26)
sh = [2 * b + 1 for b in B]
e = [acb(0, t).exp() for t in ang]
dist = []
for c in range(4):
    a = np.ascontiguousarray(z['m0_c%d' % c].T).view('<u8').reshape(-1, 2)
    hi, lo = a[:, 1].tolist(), a[:, 0].tolist()
    v = [0] * len(lo)
    for i in np.flatnonzero(a.any(1)).tolist():
        x = ((hi[i] & (2**63 - 1)) << 64) + lo[i]
        v[i] = fmpz(-x if hi[i] >> 63 else x)
    # Horner scheme by polynomials with ball coefficients
    rows = [acb_poly(v[i:i + sh[2]])(e[2]) for i in range(0, len(v), sh[2])]
    rows = [acb_poly(rows[i:i + sh[1]])(e[1]) for i in range(0, len(rows), sh[1])]
    s = acb_poly(rows)(e[0]) * acb(0, -(B[0] * ang[0] + B[1] * ang[1] + B[2] * ang[2]) + ang[3]).exp() / fmpz(2)**120
    if c > 1: s *= acb(0, 1)
    dist.append(abs(P[c][0] - s) * (ell if c < 2 else vu * 10**6))
top = lambda x: float(x.upper()) * (1 + 1e-12)
print('distance from the torus point at most: Jupiter %.4e km, Saturn %.4e km; velocities %.4e, %.4e mm/s' % tuple(top(d) * 1.0001 for d in dist))
one = vu / ell * 10**6   # velocity (mm/s) that belongs to 1 km
D = max(top(dist[0]), top(dist[1]), top(dist[2] / one / arb('2.4825')), top(dist[3] / one))
print('velocity ball for 1 km: %.8f and %.8f mm/s' % (float((one * arb('2.4825')).mid()), float(one.mid())))
print('RESULT start chain 2 distance %.6f km' % (D * (1 + 1e-6) + 5e-7))
