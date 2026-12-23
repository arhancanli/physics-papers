"""The operators of Section 7 for filled bands of free fermions, where every step can be computed: P has rank one and the answer is known.
H = 1 - p is flat, so Qb = p Q p + (1-p) Q (1-p), K = Q - Qb and V_Gamma = exp(-2 pi i (Q_Omega - K_Gamma)).
  hall : the filled Kapit-Mueller band at flux 1/3 (integer quantum Hall state);   atom : a trivial insulator (staggered potential)
usage: flux_free.py hall|atom L length"""
import sys, numpy as np
kind, L, ell = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); pi = np.pi; n = L*L; x, y = np.arange(n) % L, np.arange(n)//L; I = np.eye(n)
if kind == 'hall':
    phi = 1/3; Nf = round(phi*n); h = np.zeros((n, n), complex)
    for a in range(-6, 7):
        for b in range(-6, 7):
            if a*a+b*b > 36: continue
            X, Y = x-a, y-b; m, k = X//L, Y//L; j = (X-m*L)+L*(Y-k*L)     # hop from (X,Y) = site j + (m L, k L) to (x,y)
            h[np.arange(n), j] += (-1)**(a+b+a*b)*np.exp(-pi/2*(1-phi)*(a*a+b*b)-1j*pi*phi*(x*Y-y*X))*(-1.)**(Nf*m*k)*np.exp(1j*pi*phi*(m*L*(Y-k*L)-k*L*(X-m*L)))
    N = Nf
else:
    h = np.diag(1.5*(-1.)**(x+y)).astype(complex); N = n//2
    for a, b in ((1, 0), (0, 1)):
        j = (x+a) % L+L*((y+b) % L); h[j, np.arange(n)] -= .5; h[np.arange(n), j] -= .5
w, U = np.linalg.eigh(h); u = U[:, :N]; p = u@u.conj().T; q = I-p
def K(g): a = p@(g[:, None]*q); return a+a.conj().T
def expo(A): e, v = np.linalg.eigh((A+A.conj().T)/2); return (v*np.exp(-2j*pi*e))@v.conj().T
c = L//2; s = L//2; ya, yb = c-ell/2-.5, c+ell/2-.5                      # Omega: a square, Gamma on its right side from a (below) to b
Om = 1.*((x >= c-s) & (x < c) & (y >= c-s//2) & (y < c+s//2)); near = 1.*((y > ya) & (y < yb) & (abs(x-c+.5) < s/2))
kO = K(Om); kG = .5*(near[:, None]*kO+kO*near); u1 = expo(np.diag(Om)-kG)@u; p1 = u1@u1.conj().T
g1, g2 = 1.*(x >= c), 1.*(y >= c); k1, k2 = K(g1), K(g2); box = 1.*((abs(x-c+.5) < L/4) & (abs(y-c+.5) < L/4))
sig = (-2j*pi*np.einsum('ij,j,ji->', p, box, (k1@k2-k2@k1)@p)).real
B = 1.*((abs(x-c+.5) < ell/2) & (abs(y-ya) < ell/2)); kB = K(B); qb = np.diag(B)-kB; VB = expo(qb)
def det(v):
    with np.errstate(all='ignore'): sg, lg = np.linalg.slogdet(v.conj().T@(VB@v))
    return sg*np.exp(lg)
def var(A, r): return np.trace(r@A@A).real-np.trace(r@A@r@A).real
Q0, Q1 = np.trace(p*B).real, np.trace(p1*B).real; l0, l1 = det(u), det(u1); r = l1/l0
print('%s, torus %dx%d, N = %d, gap %.3f, Hall conductance %.4f, segment length %d' % (kind, L, L, N, w[N]-w[N-1], sig, ell))
print('charge at a: %.4f bare, %.4f dressed; at b: %.4f' % (Q1-Q0+0., np.trace((p1-p)@qb).real, ((np.diag(p1)-np.diag(p)).real*((abs(x-c+.5) < ell/2) & (abs(y-yb) < ell/2))).sum()))
print('spread^2 of the dressed charge: %.4f before, %.4f after; of the bare charge: %.3f before, %.3f after' % (abs(var(qb, p)), var(qb, p1), var(np.diag(B), p), var(np.diag(B), p1)))
e0 = np.exp(-2j*pi*Q0); cut = lambda v: v if abs(v) > 5e-5 else 0.
print('loop: <V_B> = %.4f%+.4fi, against exp(-2 pi i <Q_B>) = %.4f%+.4fi; ratio with the excitation inside %.3f%+.3fi' % (cut(l0.real), cut(l0.imag), cut(e0.real), cut(e0.imag), cut(r.real), cut(r.imag)))
want = round(sig); ok = abs(Q1-Q0-want) < .15 and abs(r-1) < .2 and abs(l0-e0) < 1e-6 and var(qb, p1) < .1
print('RESULT flux_free %s' % ('OK' if ok else 'FAIL'))
