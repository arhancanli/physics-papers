"""Second program, ordinary floating point (a test, not a certificate): the six numbers on a grid (even functions, cosine transform, split steps)
and the contour sum by a formula in momentum space.  For the given input lines the results must lie below the certified ones.
    check_float.py LOG FILE.in [identifier ...]      compares at the upper and at the lower end of the interval of nu"""
import sys, os, numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss

def contour_sum(Vs, Vw, H, Cs, Cw, X=0., K=48, column_rule=False):
    """S = sum over closed walks through a step to the right, times the number of steps upwards; None if the growth rate is >= 0.97"""
    if X > Cs*Cw: f = (X/(Cs*Cw))**.5; Cs *= f; Cw *= f
    N = np.zeros((8, 8)); up = np.zeros((8, 8)); dx = (1, 0, -1, 0); dy = (0, 1, 0, -1); sh = np.zeros((8, 8, 2))
    for e in range(4):                      # state: last step e, parity p of the column where it ends
        for p in range(2):
            for d in range(4):
                if (e+2) % 4 == d: continue
                v = d if d % 2 else e; letter = p if (v == 3 and not column_rule) else 1-p       # 0 = s
                w = H if d % 2 == 0 and e % 2 == 0 else ((Vs, Vw)[letter] if d % 2 and e % 2 else (Cs, Cw)[letter])
                i, j = 2*d+(p+dx[d]) % 2, 2*e+p; N[i, j] = w; up[i, j] = w*(d == 1); sh[i, j] = dx[d], dy[d]
    if max(abs(np.linalg.eigvals(N))) >= .97: return None
    k = 2*np.pi*np.arange(K)/K; A, B = np.meshgrid(k, k, indexing='ij'); ph = np.exp(1j*(A[..., None, None]*sh[..., 0]+B[..., None, None]*sh[..., 1]))
    G = np.linalg.inv(np.eye(8)-N*ph); return float(sum((G@(up*ph)@G)[..., r, r].mean().real for r in (0, 1)))

def eps0(x, y):
    from scipy.special import ellipe
    s = x+y+1e-300; return -(2/np.pi)*s*ellipe(np.minimum(4*x*y/s**2, 1))

class Table:
    """lower bound of eps_u by interpolation in the nodes of table.txt"""
    def __init__(self, fn):
        t = open(fn).read().split(); a, b = int(t[0]), int(t[1]); v = np.array(t[2:], float); self.M, self.S, self.T = v[:a], v[a:a+b], v[a+b:].reshape(a, b)
        for i in range(1, a-1):                 # chords to the exact value at m = 1 (Section 10.1)
            for j in range(i): w = (self.M[i]-self.M[j])/(self.M[-1]-self.M[j]); self.T[i] = np.maximum(self.T[i], (1-w)*self.T[j]+w*self.T[-1])
    def __call__(self, x, y, u):
        X, Y = np.maximum(x, y)+1e-300, np.minimum(x, y); m = np.minimum(Y/X, 1); s = u/(X+u); M, S, T = self.M, self.S, self.T
        i = np.clip(np.searchsorted(M, m, 'right')-1, 0, len(M)-2); k = np.clip(np.searchsorted(S, s, 'right')-1, 0, len(S)-2); p = (m-M[i])/(M[i+1]-M[i]); q = (s-S[k])/(S[k+1]-S[k])
        return (X+u)*((1-p)*((1-q)*T[i, k]+q*T[i, k+1])+p*((1-q)*T[i+1, k]+q*T[i+1, k+1]))

def six(V, nu, T, c, hi, h=None):
    """V: function on x,y >= 0 ; even functions on (0,hi)^2, midpoints, cosine basis"""
    from scipy.fft import dctn, idctn
    n = int(round(hi/(h or min(.025, nu**.5/8)))); z = (np.arange(n)+.5)*hi/n; X, Y = np.meshgrid(z, z, indexing='ij'); v = V(X, Y); ns = max(8, int(np.ceil(T/.6))); dt = T/ns
    k2 = (np.pi*np.arange(n)/hi)**2; heat = np.exp(-dt*nu*nu/4*(k2[:, None]+k2[None])); half = np.exp(-dt*v/2)
    def ev(p):
        for _ in range(ns): p = half*idctn(heat*dctn(half*p, type=2, norm='ortho'), type=2, norm='ortho')
        return p*np.exp(nu*T)
    S, W, F = z > c, z <= c, z > -1; chi = lambda P: np.outer(P[0], P[1]); out = []
    for P, Q in (((S, S), (S, S)), ((W, W), (W, W)), ((S, W), (W, S)), ((S, S), (F, W)), ((W, W), (F, S)), ((S, S), (W, W))):
        a, b = chi(P), chi(Q); p = a*np.exp(-np.maximum(v, 0)/nu)+1e-30*a; old = 0
        for _ in range(30):
            q = a*ev(b*ev(p)); lam = np.sqrt((q*q).sum()/(p*p).sum()); p = q/np.abs(q).max()
            if abs(lam-old) < 1e-4*lam: break
            old = lam
        out.append(lam**.25)
    return out

if __name__ == '__main__':
    guard(100); log = {l.split()[1]: l.split() for l in open(sys.argv[1]) if l.startswith('RUN')}; ids = sys.argv[3:]; bad = n = 0; tab = None; ratio = []
    for l in open(sys.argv[2]):
        t = l.split()
        if t[0] != 'RUN': tab = Table(os.path.join(os.path.dirname(sys.argv[2]) or '.', t[0])) if t[0] not in ('FREE', 'SMALL') else tab; continue
        if ids and t[1] not in ids: continue
        a1, a2, u1, u2 = map(float, t[2:6]); g = log[t[1]]; r = float(g[5]); k = 9 if t[6] == 'XY' else 18; nu, _, T, m, c, hi = (float(z) for z in t[k:k+6])
        if k == 9: X, Y = float(t[7]), float(t[8]); E = lambda a, i, z: ((X-a)**2+(Y-a)**2)/2+float(eps0(X, Y)); e = lambda x, y, u: eps0(x, y)
        else: C = np.array(t[6:18], float).reshape(4, 3); E = lambda a, i, z: C[i] @ (1, z, z**.5); e = tab
        cert = [float(g[g.index(s)+1]) for s in ('Vs', 'Vw', 'H', 'Cs', 'Cw', 'X')]; S = float(g[g.index('tot')+1]); res = []
        for z, TT in ((nu, T), (nu/r, T*r*r)):
            V = lambda x, y: np.minimum.reduce([(x-a)**2+(y-a)**2+2*e(x, y, u)-2*E(a, 2*i+j, z) for i, a in enumerate((a1, a2)) for j, u in enumerate((u1, u2))])
            w = six(V, z, TT, c, hi+.3); s = contour_sum(*w); over = max(p/q for p, q in zip(w, cert)); res.append((s, over)); bad += s is None or s > S or over > 1; n += 1
        print('%s nu %.5f r %.4f certified S %.4f ; grid: S %.4f and %.4f, largest quotient of the six numbers %.3f and %.3f' % (t[1], nu, r, S, res[0][0], res[1][0], res[0][1], res[1][1]), flush=True)
    print('comparisons %d, above the certified value %d, %.0f MB' % (n, bad, rss())); print('RESULT', 'PASS' if n and not bad else 'FAIL'); sys.exit(0 if n and not bad else 1)
