# Taylor jets of order 3 in ordinary floating point (helper of field_check.py and tests.py; nothing here is used by the certificates)
import numpy as np
from loop1 import T3 as T
ax = range(3)
def mul(p, q): r = np.zeros(np.broadcast_shapes(p.shape, q.shape)); np.add.at(r, T.PC, p[T.PA]*q[T.PB]); return r
def power(p, e):                                                  # p^e
    c = p[0]; d = p.copy(); d[0] = 0; d2 = mul(d, d); d3 = mul(d2, d); r = e*c**(e-1)*d+e*(e-1)/2*c**(e-2)*d2+e*(e-1)*(e-2)/6*c**(e-3)*d3; r[0] = c**e; return r
def shapes(B):
    """from the coefficients (3, 20, n) of B: moduli of the derivatives of n = B/|B| (projected as in (4.1) of the paper) and of |B|"""
    b2 = mul(B[0], B[0])+mul(B[1], B[1])+mul(B[2], B[2]); b = power(b2, .5); bi = power(b2, -.5); n = np.stack([mul(q, bi) for q in B]); n0 = n[:, 0]
    def d(f, *i):
        e = [0, 0, 0]
        for j in i: e[j] += 1
        m = T.I[tuple(e)]; return f[..., m, :]*T.fac[m]
    nr = lambda v: np.sqrt((v*v).sum(0)); perp = lambda v: v-n0*(v*n0).sum(0); D1 = [d(n, i) for i in ax]
    return dict(b=b[0], r1=np.array([nr(q) for q in D1]), r2=np.array([[nr(perp(d(n, i, j))) for j in ax] for i in ax]), r3=np.array([[[nr(perp(d(n, i, j, g)+(D1[i]*D1[j]).sum(0)*D1[g])) for g in ax] for j in ax] for i in ax]),
                s1=np.array([abs(d(b, i)) for i in ax]), s2=np.array([[abs(d(b, i, j)) for j in ax] for i in ax]), s3=np.array([[[abs(d(b, i, j, g)) for g in ax] for j in ax] for i in ax]))
