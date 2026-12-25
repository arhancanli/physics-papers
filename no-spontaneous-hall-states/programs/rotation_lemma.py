# The three ingredients of Lemma 2.2 on a ring of four sites with spin: the mean of a rotation and its inverse multiplies a hopping
# term by a cosine; a rotation by pi/2 reverses the source; mixing the rotated states raises the entropy by at least x^2 / (2 |J|^2).
import numpy as np, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); bad = 0
def modes(n):
    Z = np.diag([1., -1.]); a = np.array([[0, 1.], [0, 0]]); out = []
    for k in range(n):
        m = np.eye(1)
        for j in range(n): m = np.kron(m, Z if j < k else (a if j == k else np.eye(2)))
        out.append(m)
    return out
dg = lambda x: x.conj().T
def check(ok, text):
    global bad; bad += not ok; print(('ok   ' if ok else 'FAIL ') + text)
f = modes(8); I = np.eye(256); up, dn = f[:4], f[4:]; ph = [(-1) ** x * dg(dn[x]) for x in range(4)]; ring = [(0, 1), (1, 2), (2, 3), (0, 3)]; t = {b: rng.normal() for b in ring}
def expi(X): e, v = np.linalg.eigh(X); return (v * np.exp(1j * e)) @ dg(v)
def entropy(r): e = np.linalg.eigvalsh(r); e = e[e > 1e-15]; return -(e * np.log(e)).sum()
n = lambda c, x: dg(c[x]) @ c[x]
hop = lambda x, y: t[x, y] * sum(dg(c[x]) @ c[y] + dg(c[y]) @ c[x] for c in (up, dn))
for name, low, W in (('spin', dn, 3 * np.eye(4) + .6 * np.roll(np.eye(4), 1, 0) + .6 * np.roll(np.eye(4), -1, 0)), ('pseudospin', ph, 3 * np.eye(4))):
    HI = .5 * sum(W[x, y] * (n(up, x) + n(dn, x) - I) @ (n(up, y) + n(dn, y) - I) for x in range(4) for y in range(4))
    R = [1j * dg(low[x]) @ up[x] - 1j * dg(up[x]) @ low[x] for x in range(4)]; psi = rng.uniform(0, np.pi / 2, size=4); u = expi(sum(p * r for p, r in zip(psi, R)))
    check(all(np.linalg.norm(HI @ r - r @ HI) < 1e-10 for r in R), name + ': the interaction commutes with every R_x')
    check(max(np.linalg.norm(.5 * (dg(u) @ hop(x, y) @ u + u @ hop(x, y) @ dg(u)) - np.cos(psi[x] - psi[y]) * hop(x, y)) for x, y in ring) < 1e-9, name + ': mean of rotated hopping terms = cos(psi_x - psi_y) times the term')
    x, y = (0, 2) if name == 'spin' else (0, 1); cur = lambda c: 1j * (dg(c[x]) @ c[y] - dg(c[y]) @ c[x]); J = cur(up) - cur(low); u2 = expi(np.pi / 2 * (R[x] + R[y]))
    if name == 'pseudospin': check(np.linalg.norm(J - cur(up) - cur(dn)) < 1e-10, 'pseudospin: this source is the charge current between opposite sublattices')
    check(np.linalg.norm(dg(u2) @ J @ u2 + J) < 1e-9 and np.linalg.norm(u2 @ J @ dg(u2) + J) < 1e-9, name + ': rotation by pi/2 reverses the source')
    e, v = np.linalg.eigh(sum(hop(*b) for b in ring) + HI + .7 * J); r = (v * np.exp(e[0] - e)) @ dg(v); r = r / np.trace(r).real; mix = .5 * r + .25 * (u2 @ r @ dg(u2) + dg(u2) @ r @ u2)
    gain, bound = entropy(mix) - entropy(r), .5 * (np.trace(r @ J).real / np.linalg.norm(J, 2)) ** 2
    check(gain >= bound > 0, name + ': entropy gain %.4f >= bound %.4f' % (gain, bound))
print('RESULT ok' if not bad else 'RESULT FAIL')
