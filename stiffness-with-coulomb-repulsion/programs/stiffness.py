"""Energy of a twist for the bosons (hopping 1, half filling, Ewald's sum) on the torus 4 x 2 x 2, exact diagonalisation (12870 states),
and the sizes at which ONE measurement (the same at all sites) gives a positive bound. The theorems speak about large cubes; this is a comparison, no proof.
Results of stiffness_mc.c (Monte Carlo on larger cubes, run separately) are compared with the same exact numbers."""
import numpy as np
from scipy.special import erfc
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh
from common import check, must_fail, end
L = (4, 2, 2); M = 16
X = [(a, b, c) for c in range(2) for b in range(2) for a in range(4)]; ix = {p: i for i, p in enumerate(X)}
def V(z, al=.9, K=14):
    g = np.arange(-K, K+1); A, B, C = np.meshgrid(g, g, g, indexing='ij')
    t = np.sqrt((z[0]+4*A)**2+(z[1]+2*B)**2+(z[2]+2*C)**2); m = t > 1e-9
    s = np.sum(erfc(al*t[m])/t[m])-(0 if m.all() else 2*al/np.sqrt(np.pi))
    p = [2*np.pi*A/4, np.pi*B, np.pi*C]; k2 = p[0]**2+p[1]**2+p[2]**2; m = k2 > 0
    return s+np.sum(4*np.pi/k2[m]*np.exp(-k2[m]/4/al**2)*np.cos(p[0]*z[0]+p[1]*z[1]+p[2]*z[2])[m])/M-np.pi/al**2/M
Vm = np.array([[V(np.subtract(a, b)) for b in X] for a in X])
st = np.array([c for c in range(1 << 16) if bin(c).count('1') == 8]); pos = np.full(1 << 16, -1); pos[st] = np.arange(len(st))
occ = (st[:, None] >> np.arange(16)) & 1; W = .5*np.einsum('cx,cx->c', (occ-.5)@Vm, occ-.5)
def hop(i, y):
    s = np.nonzero((occ[:, i] == 1) & (occ[:, y] == 0))[0]; return pos[st[s] ^ (1 << i) ^ (1 << y)], s
def low(r, psi):
    R = []; C = []; D = []
    for i, p in enumerate(X):
        for j in range(3):
            q = list(p); q[j] = (q[j]+1) % L[j]; t, s = hop(i, ix[tuple(q)]); f = np.exp(1j*psi/4*(j == 0))
            R += [t, s]; C += [s, t]; D += [np.full(len(s), -f), np.full(len(s), -np.conj(f))]
    H = coo_matrix((np.concatenate(D), (np.concatenate(R), np.concatenate(C))), shape=(len(st),)*2).tocsr()+diags(r*W)
    e, v = eigsh(H, k=1, which='SA', v0=np.ones(len(st), complex)); return e[0], v[:, 0]
def one(Lx, m, c0, T, wrr):
    """best bound of one measurement for the twist pi along Lx on m sites: one slow mode with C = c0 m, T and W_rr per site.
    To lowest order in the strength s it is s m (lam c0^2 m - p), p = T/2+|W_rr|: positive only if lam c0^2 m > p"""
    lam = 2-2*np.cos(np.pi/Lx); k = np.logspace(-4, -.01, 4000); s = 4*k**2/(1+k**2)**2; w = (1-k**2)/(1+k**2)
    gain = lam*(np.sqrt(s)/(1+k**2)*c0*m+np.sqrt(s)*k**2/2/(1+k**2))**2/(s*c0*m+1-s/2); return np.max(gain-(1-(1+k**2)**-2)*T*m+(1-w**2)*wrr*m)
m2 = {0.: .0419, 1.: .0213, 2.07: .0001}; mid = None
for r in (0., 1., 2.07):
    e, v = low(r, 0.); S = [(low(r, p)[0]-e)/p**2 for p in (.05, np.pi/4, np.pi/2)]; print('r=%.2f: (E(phi)-E(0))/(phi^2 M/16) at phi = 0.05, pi/4, pi/2: %.4f %.4f %.4f' % ((r,)+tuple(S)))
    check('twist energy between 2 m^2(r) and 0.2887, r=%.2f' % r, 2*m2[r] < min(S) and max(S) < 1/2/np.sqrt(3), '%.4f < %.4f .. %.4f < 0.2887' % (2*m2[r], min(S), max(S)))
    C = np.zeros((M, M), complex)
    for x in range(M):
        C[x, x] = .5
        for y in range(M):
            if y != x: t, s = hop(y, x); C[x, y] = np.vdot(v[t], v[s])
    c0 = np.linalg.eigvalsh(C)[-1]/M; T = sum(2*C[i, ix[tuple((p[j]+(j == q)) % L[j] for j in range(3))]].real for i, p in enumerate(X) for q in range(3))/M
    wrr = r*(np.vdot(v, W*v).real-M*Vm[0, 0]/8)/M; lam = 2-2*np.cos(np.pi/4); here = one(4, 16, c0, T, wrr); cube = [one(n, n**3, .2, T, wrr) for n in (4, 8, 16, 32)]
    print('   largest eigenvalue of C: %.3f M, T = %.3f M, W_rr = %.3f M; lam c0^2 m = %.2f on 16 sites and %.2f on 4 x 4 x 4, p = %.2f' % (c0, T, wrr, lam*c0**2*16, lam*c0**2*64, T/2+abs(wrr)))
    print('   best bound of one measurement at the twist pi: 16 sites %.4f, exact %.3f; estimate for cubes of side 4, 8, 16, 32 with the eigenvalue 0.2 M: %.2f %.2f %.2f %.2f' % ((here, low(r, np.pi)[0]-e)+tuple(cube)))
    check('one measurement gives nothing on 16 sites, and (estimate) a positive bound on cubes that grows with the side, r=%.2f' % r, here <= 0 and 0 < cube[0] < cube[1] < cube[2] < cube[3])
e, _ = low(60., 0.); s = (low(60., np.pi/2)[0]-e)/(np.pi/2)**2
must_fail('the charge crystal at r = 60 has the stiffness 0.0426 that is proved at r = 1', s < .0426, '%.5f' % s)
e, _ = low(1., 0.); must_fail('electrons without pairs would have the period 2 pi of the bosons at the twist pi', low(1., np.pi)[0]-e > 1, 'E(pi)-E(0) = %.3f, not 0' % (low(1., np.pi)[0]-e))
end()
