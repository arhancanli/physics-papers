"""Hall conductance matrix of the two ground states from their explicit wave functions (Laughlin states sampled on the sites).
States at the twist theta: (A_q f)(r) = e^{i q.r/2} f(r - d(q)), d(q) = l^2 (-q2, q1), q_j = theta_j/L_j, applied to each particle.
sigma = -2 pi i P [d1 P, d2 P] P by central differences.  W_1, W_2 by discretised parallel transport.
usage: hall_wave.py L1 L2 N [thread]"""
import sys, itertools, numpy as np
from math import comb
L1, L2, N = map(int, sys.argv[1:4]); THREAD = len(sys.argv) > 4
pi = np.pi; M = L1*L2; phi = 2*N/M; l2 = 1/(2*pi*phi); om = 1j*L2/L1

def theta1(z):
    k = np.arange(-12, 12); z = np.asarray(z)[..., None]
    return (np.where(k % 2, -1, 1)*np.exp(1j*pi*om*(k+.5)**2+2j*pi*(k+.5)*z)).sum(-1)
def centre(a, Z):                                   # the two functions of the centre of mass
    out = np.zeros(Z.shape, complex)
    for k in range(-9, 10): out += np.exp(2j*pi*om*(k+a/2)**2+4j*pi*(k+a/2)*Z)
    return out

D = comb(M, N)
conf = np.fromiter(itertools.chain.from_iterable(itertools.combinations(range(M), N)), np.int8, D*N).reshape(D, N)
x, y = (conf % L1).astype(np.int8), (conf//L1).astype(np.int8)
T = theta1((np.arange(-L1+1, L1)[:, None]+1j*np.arange(-L2+1, L2)[None])/L1)**2
J = np.ones(D, complex)
for i in range(N):
    for j in range(i): J *= T[x[:, i]-x[:, j]+L1-1, y[:, i]-y[:, j]+L2-1]
sx, sy = x.sum(1, dtype=float), y.sum(1, dtype=float)
syy, sxy = (y.astype(float)**2).sum(1), (x.astype(float)*y).sum(1)

def frame(t):
    q = (t[0]/L1, t[1]/L2); a, b = -l2*q[1], l2*q[0]
    X, Y = sx-N*a, sy-N*b; YY = syy-2*b*sy+N*b*b; XY = sxy-a*sy-b*sx+N*a*b
    w = J*np.exp(.5j*(q[0]*sx+q[1]*sy)-pi*phi*YY+1j*pi*phi*XY)
    return np.stack([w*centre(s, (X+1j*Y)/L1) for s in (0, 1)], 1)
def orth(B):
    w, V = np.linalg.eigh(B.conj().T@B); return B@(V@np.diag(w**-.5)@V.conj().T), V@np.diag(w**-.5)@V.conj().T
def sigma(t, h=2e-4):
    Q, S = orth(frame(t)); d = []
    for e in ((h, 0), (0, h)):
        F = (frame((t[0]+e[0], t[1]+e[1]))-frame((t[0]-e[0], t[1]-e[1])))/(2*h)@S
        d.append(F-Q@(Q.conj().T@F))
    s = -2j*pi*(d[0].conj().T@d[1]-d[1].conj().T@d[0])
    ideal = np.linalg.norm(L2*d[1]-1j*L1*d[0])/np.linalg.norm(L1*d[0])
    metric = 4*pi*L1/L2*(d[0].conj().T@d[0])          # (3.3): the same matrix from the length of the derivative
    return s, ideal, np.linalg.norm(s-metric, 2), Q

G, ev, tr, idl, met, ltq, uni = 4, [], 0, 0, 0, 0, 0
for i in range(G):
    for j in range(G):
        s, e, m, Q = sigma((2*pi*i/G+.1, 2*pi*j/G+.2)); w = np.linalg.eigvalsh(s)
        ev.append(w); tr += w.sum()/G**2; idl = max(idl, e); met = max(met, m)
        if i*j == 1:
            for z in range(M):
                k = (conf == z).any(1); R = Q[k].conj().T@Q[k]; c = np.trace(R).real/2
                ltq = max(ltq, np.linalg.norm(R-c*np.eye(2), 2)); uni = max(uni, abs(c-phi/2))
ev = np.array(ev)
print('wave functions, flux %.4f, torus %dx%d, N = %d, configurations %d' % (phi, L1, L2, N, D))
print('eigenvalues of sigma on a 4x4 grid of twists: %.4f to %.4f; trace %.4f to %.4f, mean trace %.6f' % (ev.min(), ev.max(), ev.sum(1).min(), ev.sum(1).max(), tr))
print('largest non-scalar part of P n_z P: %.0e, largest density error: %s' % (ltq, '%.0e' % uni if uni > 1e-10 else '0'))
ok = abs(tr-1) < 1e-5 and idl < 1e-6 and met < 1e-6 and ev.min() > 0
print('ideal relation and curvature = metric: %s' % ('hold to 1e-6' if idl < 1e-6 and met < 1e-6 else 'FAIL'))
for t in ((.1, .2), (3.2, 1.8), (3., 1.)):
    print('at twist (%.1f,%.1f): sigma %.5f %.5f' % (*t, *np.linalg.eigvalsh(sigma(t)[0])))
if THREAD:                                           # W_j = u_j^* (transport along theta_j from t0 to t0 + 2 pi e_j)
    t0, n = np.array((.3, -1.1)), 40; Q0 = orth(frame(t0))[0]; W = []
    for e, u in ((np.array((1., 0)), np.exp(-2j*pi*sx/L1)), (np.array((0, 1.)), np.exp(-2j*pi*sy/L2))):
        Q = Q0
        for k in range(1, n+1):
            B = orth(frame(t0+2*pi*k/n*e))[0]; U, _, V = np.linalg.svd(B.conj().T@Q); Q = B@(U@V)
        W.append(Q0.conj().T@(u[:, None]*Q))
    a, b = np.linalg.norm(W[0]@W[1]+W[1]@W[0], 2), np.linalg.norm(W[0]@W[1]-W[1]@W[0], 2); r = np.linalg.eigvals(W[0]); r = r[0]/r[1]
    print('threadings: |W1 W2 + W2 W1| = %.3f, |W1 W2 - W2 W1| = %.3f, ratio of the eigenvalues of W1 = %.2f' % (a, b, r.real)); ok = ok and a < .2 and b > 1.8
print('RESULT hall_wave %s' % ('OK' if ok else 'FAIL'))
