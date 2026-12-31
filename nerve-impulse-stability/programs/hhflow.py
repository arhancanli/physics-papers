"""Travelling-wave ODE of the 1952 Hodgkin-Huxley equations, Taylor series in high precision (python-flint arb).
z in ms (lab time at a fixed place), V in mV depolarisation: V''/K = V' + G(V,n,m,h); w' = phi*(a_w - (a_w+b_w) w).
Every series coefficient is one call of coef(k): the same routine serves the time Taylor steps and the unstable manifold."""
import flint
from flint import arb, ctx, arb_mat
from operator import mul
def conv(a, b, k, lo=0):            # sum_{j=lo}^{k} a_j b_{k-j}
    return sum(map(mul, a[lo:k+1], b[k-lo::-1] if k-lo >= 0 else []), arb(0))
def q(s): 
    p, r = (s.split('/')+['1'])[:2]; return arb(flint.fmpq(int(p), int(r)))
class HH:
    names = 'V W n m h b b2 b4 b8 c an am bh An Bn Am Bm Ah gn gm gh n2 n4 m2 m3 mh G'.split()
    def __init__(s, K, temp='37/2'):
        s.K = arb(K); s.phi = arb(3)**((q(temp)-q('63/10'))/10)
        s.gK, s.gNa, s.gl = arb(36), arb(120), q('3/10'); s.VK, s.VNa, s.Vl = arb(-12), arb(115), q('10613/1000')
        s.e1, s.e25, s.e3 = arb(1).exp(), q('5/2').exp(), arb(3).exp()
    def start(s, X, N):
        for a in s.names: setattr(s, a, [arb(0)]*(N+2))
        s.V[0], s.W[0], s.n[0], s.m[0], s.h[0] = X
    def coef(s, k):                 # all k-th coefficients from V_k, n_k, m_k, h_k and the lower ones
        V, ph = s.V, s.phi
        if k == 0:
            s.b[0] = (-V[0]/80).exp(); s.c[0] = (-V[0]/18).exp()
        else:
            jV = s.jV; jV[k] = k*V[k]
            t = conv(jV, s.b, k, 1)/k; s.b[k] = -t/80
            t = conv(jV, s.c, k, 1)/k; s.c[k] = -t/18
        s.b2[k] = conv(s.b, s.b, k); s.b4[k] = conv(s.b2, s.b2, k); s.b8[k] = conv(s.b4, s.b4, k)
        En, Em, Eh = s.En, s.Em, s.Eh
        d = 1 if k == 0 else 0
        En[k] = s.e1*s.b8[k]-d; Em[k] = s.e25*s.b8[k]-d; Eh[k] = s.e3*s.b8[k]+d
        num = ((10*d-V[k])/100, (25*d-V[k])/10, arb(d))
        for y, E, r in ((s.an, En, num[0]), (s.am, Em, num[1]), (s.bh, Eh, num[2])):
            y[k] = (r - (conv(E, y, k, 1) if k else 0))/E[0]
        s.Ah[k] = 7*s.b4[k]/100*ph; s.An[k] = ph*s.an[k]; s.Am[k] = ph*s.am[k]
        s.gn[k] = s.An[k]+ph*s.b[k]/8; s.gm[k] = s.Am[k]+4*ph*s.c[k]; s.gh[k] = s.Ah[k]+ph*s.bh[k]
        s.n2[k] = conv(s.n, s.n, k); s.n4[k] = conv(s.n2, s.n2, k)
        s.m2[k] = conv(s.m, s.m, k); s.m3[k] = conv(s.m2, s.m, k); s.mh[k] = conv(s.m3, s.h, k)
        U = s.V0
        s.G[k] = s.gK*(conv(s.n4, V, k)-s.VK*s.n4[k])+s.gNa*(conv(s.mh, V, k)-s.VNa*s.mh[k])+s.gl*(V[k]-s.Vl*d)
        return (s.W[k], s.K*(s.W[k]+s.G[k]), s.An[k]-conv(s.gn, s.n, k), s.Am[k]-conv(s.gm, s.m, k), s.Ah[k]-conv(s.gh, s.h, k))
    def series(s, X, N):
        s.start(X, N); s.V0 = None
        s.jV = [arb(0)]*(N+2); s.En = [arb(0)]*(N+2); s.Em = [arb(0)]*(N+2); s.Eh = [arb(0)]*(N+2)
        for k in range(N+1):
            f = s.coef(k)
            for a, y in zip((s.V, s.W, s.n, s.m, s.h), f): a[k+1] = y/(k+1)
        return [a[:N+1] for a in (s.V, s.W, s.n, s.m, s.h)]
    def rates(s, V):
        x, y = 1-V/10, q('5/2')-V/10
        an = (10-V)/100/(x.exp()-1); am = (25-V)/10/(y.exp()-1)
        return [(s.phi*a, s.phi*b) for a, b in ((an, (-V/80).exp()/8), (am, 4*(-V/18).exp()), (7*(-V/20).exp()/100, 1/((3-V/10).exp()+1)))]
    def rest(s):
        V = arb(0)
        def G(V):
            n, m, h = [a/(a+b) for a, b in s.rates(V)]
            return s.gK*n**4*(V-s.VK)+s.gNa*m**3*h*(V-s.VNa)+s.gl*(V-s.Vl)
        e = arb(2)**(-ctx.prec//3)
        for _ in range(12):
            d = (G(V+e)-G(V-e))/(2*e); V = (V-G(V)/d).mid()
        return [V, arb(0)]+[(a/(a+b)).mid() for a, b in s.rates(V)]
    def jac(s, X):                  # derivative of the vector field by first-order series in each direction
        A = [[None]*5 for _ in range(5)]
        for j in range(5):
            s.series(X, 1)
            for a, i in zip((s.V, s.W, s.n, s.m, s.h), range(5)): a[1] = arb(1 if i == j else 0)
            f = s.coef(1)
            for i in range(5): A[i][j] = f[i]
        return A
def horner(c, t):
    r = arb(0)
    for x in reversed(c): r = r*t+x
    return r
