"""Exact diagonalisation (floating point) of one hole on the layer in which each of 4 sites touches each of 4 others
(= square lattice torus of 8 sites): the lower bound of one_hole.py must lie below this energy, and nearly touches it."""
import sys, numpy as np
n = 8; A = np.arange(256)
def lowest(J, steps=160):
    bit = lambda a, i: (a >> i) & 1
    def H(v):
        r = np.zeros_like(v)
        for h in range(n):
            ok = A[bit(A, h) == 0]                                             # layer 1 words, no spin on h
            for y in range(n):
                if (y < 4) != (h < 4):
                    b = bit(ok, y); new = ok-(b << y)+(b << h); r[y][new] -= v[h][ok]   # the spin of y moves to h
            d = np.full((len(ok), 256), float(J)*n)
            for x in range(n):
                if x != h:
                    p = bit(ok, x)[:, None]; q = bit(A, x)[None, :]; u = p != q; d -= J/2*u; I, K = np.nonzero(u); r[h][ok[I] ^ (1 << x), K ^ (1 << x)] -= J/2*v[h][ok[I], K]
            r[h][ok] += d*v[h][ok]
        return r
    v = np.zeros((n, 256, 256)); 
    for h in range(n): v[h][A[bit(A, h) == 0]] = 1
    cnt = np.array([bin(a).count('1') for a in range(256)]); v *= ((cnt[:, None]+cnt[None, :]) == 7)[None]; v /= np.linalg.norm(v); al, be = [], []; u = 0*v; b = 0
    for _ in range(steps):
        w = H(v)-b*u; a = (w*v).sum(); w -= a*v; al.append(a); b = np.linalg.norm(w); u, v = v, w/b
        if b < 1e-10: break
        be.append(b)
    k = len(al); return np.linalg.eigvalsh(np.diag(al)+np.diag(be[:k-1], 1)+np.diag(be[:k-1], -1))[0]
if __name__ == '__main__':
    for a in sys.argv[1:]: print('8 rungs, J/t =', a, ': e1 = %.6f t' % lowest(float(a)), flush=True)
