# Section 4 on a chain of strips with two sites (B, A) each, time replaced by L slices: signs of the odd events, the relation
# F_(i+1)(xi, zeta) = conj F_i(zeta, xi), the closed ring of strips, and antihermitian insertions in two boxes whose slices interleave.
import numpy as np, itertools, sys
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); bad = 0
def modes(n):
    Z = np.diag([1., -1.]); a = np.array([[0, 1.], [0, 0]]); out = []
    for k in range(n):
        m = np.eye(1)
        for j in range(n): m = np.kron(m, Z if j < k else (a if j == k else np.eye(2)))
        out.append(m.astype(complex))
    return out
dg = lambda x: x.conj().T
def check(ok, text):
    global bad; bad += not ok; print(('ok   ' if ok else 'FAIL ') + text)
def expm(X, b): e, v = np.linalg.eigh(X); return (v * np.exp(-b * e)) @ dg(v)
t, V, dt = 1., 1.3, .4; odd = np.array([0, 1, 1, 0]); weight = np.array([1., dt * t, dt * t, dt * V])
left = lambda a, I: [I, dg(a), a, dg(a) @ a - .5 * I]                     # O = 1, c+, c, m at the A site left of the line
right = lambda b, I: [I, -1j * b, 1j * dg(b), -(dg(b) @ b - .5 * I)]      # Theta(O) at the B site right of the line
cross = lambda a, b: -t * (dg(a) @ b + dg(b) @ a) + V * (dg(a) @ a - .5 * np.eye(len(a))) @ (dg(b) @ b - .5 * np.eye(len(a)))
q = modes(4); I = np.eye(16); ev = sum(w / dt * (1j if p else 1) * x @ y for w, p, x, y in list(zip(weight, odd, left(q[1], I), right(q[2], I)))[1:])
check(abs(ev + cross(q[1], q[2])).max() < 1e-12, 'crossing terms = - sum of rate * iota * O Theta(O)')
def strip(b, a, I): return -t * (dg(b) @ a + dg(a) @ b) + V * (dg(b) @ b - .5 * I) @ (dg(a) @ a - .5 * I)
b1, a1 = modes(2); I4 = np.eye(4); S1 = expm(strip(b1, a1, I4), dt); RB, LA = right(b1, I4), left(a1, I4)
def strip_function(L):
    conf = list(itertools.product(range(4), repeat=L)); n = len(conf); par = np.array([sum(odd[list(c)]) % 2 for c in conf]); w = np.sqrt([np.prod(weight[list(c)]) for c in conf])
    F = np.zeros((n, n), complex)
    for i, x in enumerate(conf):
        for j, z in enumerate(conf):
            if par[i] != par[j]: continue
            M = I4; sign = 1
            for l in range(L): M = M @ S1 @ RB[x[l]] @ LA[z[l]]; sign *= (-1) ** (odd[z[l]] * sum(odd[list(x[l + 1:])]))
            F[i, j] = sign * np.trace(M) / 4
    return F * w[:, None] * w[None, :], par
L = 3; F, par = strip_function(L); ev = np.flatnonzero(par == 0); Fe = F[np.ix_(ev, ev)]
check(abs(Fe - dg(Fe)).max() < 1e-13, 'even sector: F(xi, zeta) = conj F(zeta, xi)')
def ring(strips, sgn):                                                      # normalised trace over a closed ring of strips
    c = modes(2 * strips); D = 4 ** strips; I = np.eye(D); S = expm(sum(strip(c[2 * i], c[2 * i + 1], I) for i in range(strips)), dt)
    for i in range(strips):
        x, y = left(c[2 * i + 1], I), right(c[(2 * i + 2) % (2 * strips)], I); s = sgn if i == strips - 1 else 1
        S = S @ sum(weight[k] * (1j * s if odd[k] else 1) * x[k] @ y[k] for k in range(4))
    return np.trace(np.linalg.matrix_power(S, L)) / D
for p in (1, 2):
    lhs, rhs = np.trace(np.linalg.matrix_power(Fe, 2 * p)), .5 * (ring(2 * p, 1) + ring(2 * p, -1))
    check(abs(lhs - rhs) < 1e-12 * abs(rhs), 'closed ring of %d strips: Tr T^%d = (z_+ + z_-) / 2 = %.6f' % (2 * p, 2 * p, rhs.real))
# insertions: two strips, one line, L = 4, box 1 = slices 0 and 2, box 2 = slices 1 and 3
L = 4; conf = list(itertools.product(range(4), repeat=L)); c = modes(4); I = np.eye(16); S = expm(strip(c[0], c[1], I) + strip(c[2], c[3], I), dt); O, TO = left(c[1], I), right(c[2], I)
F1 = np.zeros(256, complex)
for i, z in enumerate(conf):
    M = I4
    for l in range(L): M = M @ S1 @ LA[z[l]]
    F1[i] = np.trace(M) / 4
def kernel():
    Y = rng.normal(size=(16, 16)) + 1j * rng.normal(size=(16, 16)); p = np.array([(odd[a] + odd[b]) % 2 for a in range(4) for b in range(4)]); Y = (Y - dg(Y)) * (p[:, None] == p[None, :]); return Y / np.linalg.norm(Y, 2)
def inversions(seq): return (-1) ** sum(seq[i] > seq[j] for i in range(len(seq)) for j in range(i + 1, len(seq)))
def eps(z): return inversions([l for l in (0, 2, 1, 3) if odd[z[l]]])       # from the order box 1, box 2 to the order in time
worst = top = plain = 0; w1 = np.sqrt(weight); Q = np.array([[S @ (O[a] @ TO[b]) for b in range(4)] for a in range(4)])
for lam in (.3, 2.):
    C = [np.eye(16) + lam * kernel() for _ in range(2)]; direct = np.zeros((16, 16), complex); via = via0 = 0
    pre = [np.array([[[[Q[a, b] @ Q[a2, b2] for b2 in range(4)] for a2 in range(4)] for b in range(4)] for a in range(4)])][0]
    for x in conf:
        for y in conf:
            k = C[0][4 * x[0] + x[2], 4 * y[0] + y[2]] * C[1][4 * x[1] + x[3], 4 * y[1] + y[3]]
            if k == 0 or (sum(odd[list(x)]) % 2): continue
            wt = np.prod(w1[list(x)]) * np.prod(w1[list(y)]); io = (1j if odd[x[0]] ^ odd[x[2]] else 1) * (1j if odd[x[1]] ^ odd[x[3]] else 1)
            blocks = []                                                      # graded order of the blocks O(xi_1) Theta O(xi_1') O(xi_2) Theta O(xi_2')
            for B in ((0, 2), (1, 3)): blocks += [2 * l for l in B if odd[x[l]]] + [2 * l + 1 for l in B if odd[y[l]]]
            direct += k * wt * io * inversions(blocks) * pre[x[0], y[0], x[1], y[1]] @ pre[x[2], y[2], x[3], y[3]]
            i, j = 64 * x[0] + 16 * x[1] + 4 * x[2] + x[3], 64 * y[0] + 16 * y[1] + 4 * y[2] + y[3]; term = k * wt * F1[i] * F1[j].conj(); via += eps(x) * eps(y) * term; via0 += term
    z0 = sum(np.prod(weight[list(x)]) * abs(F1[i]) ** 2 for i, x in enumerate(conf) if sum(odd[list(x)]) % 2 == 0); val = np.trace(direct) / 16
    worst = max(worst, abs(val - via) / z0); plain = max(plain, abs(val - via0) / z0); top = max(top, abs(val) / z0 / (1 + lam ** 2))
check(worst < 1e-12, 'interleaved boxes: operator with signs = <F, eps C_1 C_2 eps F>, error %.0e' % worst); check(plain > 1e-6, 'control: without the signs eps the two sides differ, by %.0e' % plain); check(top <= 1, 'interleaved boxes: |Z_lambda| / (Z (1 + lambda^2)) = %.4f' % top)
print('RESULT ok' if not bad else 'RESULT FAIL')
