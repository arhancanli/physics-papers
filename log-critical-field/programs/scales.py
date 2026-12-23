# One vortex u = exp(i angle) in the middle of an N x N square with free boundary; test matrix W = D:K, K = sum of |block average|^2 over dyadic blocks
# of side at most a x (1 + distance to the centre).  Gain <u,Wu> and cost Tr W D^(-1/2) for growing N.  Floating point.   usage: scales.py
# W = E (1 + E* D^-1 E)^-1 E*, E = matrix of the normalised blocks; D is diagonal in the cosine basis.
import numpy as np, resource
def blocks(N, a):
    c = (N-1)/2; out = []
    def rec(i, j, b):
        dx = max(i-c, c-(i+b-1), 0); dy = max(j-c, c-(j+b-1), 0)
        if b > 1 and b > a*(1+np.hypot(dx, dy)):
            for p in (0, b//2):
                for q in (0, b//2): rec(i+p, j+q, b//2)
        else: out.append((i, j, b))
    rec(0, 0, N); return out
def run(N, a):
    bl = blocks(N, a); m = len(bl); k = np.arange(N); x = np.arange(N)
    C = np.cos(np.pi*np.outer(k, x+.5)/N)*np.sqrt(np.where(k == 0, 1, 2)/N)[:, None]          # orthonormal cosine basis
    F = np.stack([C[:, i:i+b].sum(1)/b for i, j, b in bl]); G = np.stack([C[:, j:j+b].sum(1)/b for i, j, b in bl])
    ev = 2-2*np.cos(np.pi*k/N); eps = ev[:, None]+ev[None, :]; eps[0, 0] = 1e-9
    G1 = np.zeros((m, m)); G2 = np.zeros((m, m))
    for q in range(N):                                                                        # sum over the second momentum
        w = np.outer(G[:, q], G[:, q]); G1 += w*((F/eps[:, q])@F.T); G2 += w*((F/np.sqrt(eps[:, q]))@F.T)
    c = (N-1)/2; X, Y = np.meshgrid(x-c, x-c, indexing='ij'); u = np.exp(1j*np.arctan2(Y, X))
    av = np.array([u[i:i+b, j:j+b].mean() for i, j, b in bl]); S = np.linalg.inv(np.eye(m)+G1)
    full = (abs(np.diff(u, axis=0))**2).sum()+(abs(np.diff(u, axis=1))**2).sum()
    return np.vdot(av, S@av).real, np.trace(S@G2), full, m
t = 2*np.pi*np.log(2); ok = True
for a in (.5, .25):
    old = None
    for N in (8, 16, 32, 64, 128, 256):
        g, c, f, m = run(N, a); s = ''
        if old:
            s = ' step: gain/(2 pi ln 2) = %.3f, cost = %.2f' % ((g-old[0])/t, c-old[1]); ok &= .8 < (g-old[0])/t < 1.02
            if old[2] is not None and N >= 32: ok &= (c-old[1]) < .62*old[2]
        print('a = %.2f N = %3d blocks = %3d gain = %7.3f cost = %8.3f <u,Du> = %7.3f%s' % (a, N, m, g, c, f, s)); old = (g, c, c-old[1] if old else None)
print('RESULT scales %s: the gain per octave stays, the cost per octave falls by a factor below 0.62' % ('ok' if ok else 'FAILED'))
print('memory %.0f MB' % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); raise SystemExit(0 if ok else 1)
