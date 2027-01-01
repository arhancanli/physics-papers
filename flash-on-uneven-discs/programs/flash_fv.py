"""Laser flash on uneven bodies: finite volumes, all modes of a symmetric matrix (floating point).
Nodes sit on the faces (half cells there), elements carry the conductances; a crack is a contact resistance inside an element.
Everything in units: thickness 1, area 1, conductivity and heat capacity of the sound material 1."""
import numpy as np, resource, sys
from math import e, log, pi
UNIF = None
def guard():
    p = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if p > 280: sys.exit("memory limit: %.0f MB" % p)
    return p
class Body:
    def __init__(s, M, edges, f, r, loss=None):
        n = len(M); K = np.zeros((n, n))
        for i, j, g in edges:
            K[i,i] += g; K[j,j] += g; K[i,j] -= g; K[j,i] -= g
        s.K, s.M, s.f, s.r, s.C = K.copy(), np.array(M, float), f, r, float(np.sum(M))
        if loss is not None: K[np.arange(n), np.arange(n)] += loss
        q = 1/np.sqrt(s.M); w, V = np.linalg.eigh(K*q[:,None]*q[None,:])
        s.w = np.maximum(w, 0); s.a = V.T@(f*q); s.b = V.T@(r*q); s.p = s.a*s.b; s.loss = loss is not None
        if not s.loss:
            k = np.ones(n, bool); k[0] = False; s.l = s.w[k]; s.pp = s.p[k]
            s.R = float(np.sum((s.a[k]-s.b[k])**2/s.l)); s.area = float(-s.C*np.sum(s.pp/s.l))
    def rear(s, t):                      # reading / final reading (without loss)
        return s.C*np.exp(-np.outer(np.atleast_1d(t), s.w))@s.p
    def deficit(s, t):                   # 1 - reading / final reading, without the zero mode
        return -s.C*np.exp(-np.outer(np.atleast_1d(t), s.l))@s.pp
    def half(s, level=.5):               # last time at which the reading is below the level
        t = np.geomspace(1e-6, 3, 1500)*(s.R*s.C if not s.loss else s.scale); y = s.rear(t)
        if s.loss: level = level*y.max(); i = np.argmax(y > level)-1
        else: i = np.nonzero(y < level)[0][-1]
        lo, hi = t[i], t[i+1]
        for _ in range(60):
            m = (lo+hi)/2
            if s.rear(m)[0] < level: lo = m
            else: hi = m
        return hi
    def plates(s, top, bot):             # steady resistance between isothermal faces
        n = len(s.M); u = np.zeros(n); u[top] = 1; I = np.ones(n, bool); I[top] = I[bot] = False
        u[I] = np.linalg.solve(s.K[np.ix_(I, I)], -s.K[np.ix_(I, top)].sum(1)); return 1/float(u@s.K@u)
def slab(layers, n=60, loss=None, grade=True):   # layers: (thickness, k, c, contact resistance behind it)
    M=[0.]; E=[]
    for d,k,c,rc in layers:
        for j in range(n):
            h = d/n; M[-1] += c*h/2; M.append(c*h/2); E.append((len(M)-2, len(M)-1, k/h))
        if rc: M.append(0.); E.append((len(M)-2, len(M)-1, 1/rc)); 
    M=np.array(M); f=np.zeros(len(M)); r=f.copy(); f[0]=1; r[-1]=1
    L=None
    if loss is not None: L=np.zeros(len(M)); L[0]=L[-1]=loss
    return Body(M, E, f, r, L)
def sheet(nx, nz, W, k, c, crack=None, f=None, r=None, side=None):
    """Two dimensions: width W, depth 1, face area 1. nx = number of equal columns, or the list of the column edges. crack(x,z,h) = contact resistance."""
    ed = np.linspace(0, W, nx+1) if np.ndim(nx) == 0 else np.asarray(nx, float); h = np.diff(ed); X = (ed[1:]+ed[:-1])/2; w = h/W; nx = len(h)
    hz = 1/nz; idx = lambda i,j: i*(nz+1)+j; M = np.zeros(nx*(nz+1)); E = []; straight = 0.
    for i in range(nx):
        for j in range(nz):
            x, z = X[i], (j+.5)*hz; kk, cc = k(x,z), c(x,z); q = hz/kk+(crack(x,z,hz) if crack else 0)
            M[idx(i,j)] += cc*hz/2*w[i]; M[idx(i,j+1)] += cc*hz/2*w[i]; E.append((idx(i,j), idx(i,j+1), w[i]/q)); straight += w[i]*q
            if i+1 < nx:
                g = hz/2/W/(h[i]/2/kk+h[i+1]/2/k(X[i+1],z))*(side(ed[i+1],z) if side else 1)
                E.append((idx(i,j), idx(i+1,j), g)); E.append((idx(i,j+1), idx(i+1,j+1), g))
    top = [idx(i,0) for i in range(nx)]; bot = [idx(i,nz) for i in range(nx)]
    F = np.zeros(len(M)); G = F.copy(); F[top] = w if f is None else f; G[bot] = w if r is None else r
    B = Body(M, E, F, G); B.top, B.bot, B.straight = top, bot, straight   # straight = loss of the straight uniform flow
    return B
def delam(p, W=16., nz=16, h0=.06, q=1.35):   # crack at half depth under the share p of the face, columns refined at its tip
    def steps(l):
        d = [h0]
        while sum(d) < l: d.append(d[-1]*q)
        return np.array(d)*l/sum(d)
    one = lambda x, z: 1.
    if p == 0: return sheet(4, nz, W, one, one)
    ed = np.concatenate([[0], np.cumsum(steps(W*p)[::-1]), W*p+np.cumsum(steps(W-W*p))])
    return sheet(ed, nz, W, one, one, lambda x, z, h: 1e3 if x < W*p and abs(z-.5+h/2) < h/4 else 0.)
def khalf(B): return UNIF*B.C/B.half()        # usual evaluation with the mean heat capacity, thickness 1, area 1
def karea(B): return B.C/6/B.area
def crossing(B, level):                       # time at which the deficit first falls to the level
    t = np.geomspace(1e-4, 1e4, 4000)*B.half(); i = np.nonzero(B.deficit(t) <= level)[0][0]; lo, hi = t[i-1], t[i]
    for _ in range(50):
        m = (lo+hi)/2; lo, hi = (m, hi) if B.deficit(m)[0] > level else (lo, m)
    return hi
def pace(B):                                  # (time from 60 to 80 per cent)/(time from 20 to 60 per cent), and the same for 90 to 98 and 50 to 90
    a, b, c, d, f, h = [crossing(B, q) for q in (.8, .4, .2, .5, .1, .02)]; return (c-b)/(b-a), (h-f)/(f-d)
# half time of the uniform disc from the series
g = lambda t: 1+2*sum((-1)**n*np.exp(-n*n*pi*pi*t) for n in range(1,60))
lo, hi = .05, .5
for _ in range(80):
    m=(lo+hi)/2; lo,hi = (m,hi) if g(m)<.5 else (lo,m)
UNIF = hi; C1 = UNIF*2*e; C2 = UNIF*6/log(2)
