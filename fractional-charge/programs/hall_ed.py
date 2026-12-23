"""Independent check of hall_wave.py: exact diagonalisation of the hard-core Hamiltonian in the uniform gauge; no wave function is used.
sigma = -2 pi i P (H1 H^{-2} H2 - H2 H^{-2} H1) P with H_j = dH/d theta_j.
usage: hall_ed.py L1 L2 N [factor]     factor multiplies the hopping by one site in x (1 = the model; anything else is a control)"""
import sys, itertools, numpy as np
L1, L2, N = map(int, sys.argv[1:4]); FAC = float(sys.argv[4]) if len(sys.argv) > 4 else 1.
pi = np.pi; M = L1*L2; phi = 2*N/M; Nf = 2*N; site = [(a, b) for b in range(L2) for a in range(L1)]
def hop(t, d=(0, 0)):
    K = np.zeros((M, M), complex)
    for i, (x, y) in enumerate(site):
        for j, (a, b) in enumerate(site):
            for m in range(-3, 4):
                for n in range(-3, 4):
                    X, Y = a+m*L1, b+n*L2; dx, dy = x-X, y-Y; r2 = dx*dx+dy*dy
                    if r2 > 60: continue
                    amp = (-1)**(dx+dy+dx*dy)*np.exp(-pi/2*(1-phi)*r2-1j*pi*phi*(x*Y-y*X))*(FAC if (abs(dx), dy) == (1, 0) else 1)
                    seam = (-1)**(Nf*m*n)*np.exp(1j*pi*phi*(m*L1*b-n*L2*a))
                    K[i, j] += amp*seam*np.exp(1j*(t[0]*dx/L1+t[1]*dy/L2))*(1j*dx/L1)**d[0]*(1j*dy/L2)**d[1]
    return K
conf = list(itertools.combinations(range(M), N)); idx = {c: k for k, c in enumerate(conf)}
def many(K):
    H = np.zeros((len(conf),)*2, complex)
    for k, c in enumerate(conf):
        for p, j in enumerate(c):
            rest = c[:p]+c[p+1:]
            for i in range(M):
                if i not in rest: H[idx[tuple(sorted(rest+(i,)))], k] += K[i, j]
    return H
print('exact diagonalisation, flux %.4f, torus %dx%d, N = %d, dimension %d, factor %.2f' % (phi, L1, L2, N, len(conf), FAC)); zero = 0; idl = 0
for t in ((.1, .2), (3.2, 1.8), (3., 1.)):
    w, V = np.linalg.eigh(many(hop(t))); P, Q = V[:, :2], V[:, 2:]; h1, h2 = many(hop(t, (1, 0))), many(hop(t, (0, 1)))
    a, b = (Q.conj().T@(h1@P))/w[2:, None], (Q.conj().T@(h2@P))/w[2:, None]
    s = -2j*pi*(a.conj().T@b-b.conj().T@a); zero = max(zero, abs(w[:2]).max()); idl = max(idl, np.linalg.norm(L2*b-1j*L1*a)/np.linalg.norm(L1*a))
    print('at twist (%.1f,%.1f): sigma %.5f %.5f' % (*t, *np.linalg.eigvalsh(s))); print('   gap %.4f' % w[2])
print('two lowest energies %s, ideal relation %s' % (('0 to 1e-10', 'holds to 1e-6') if zero < 1e-10 and idl < 1e-6 else ('up to %.3f' % zero, 'defect %.2f' % idl)))
print('RESULT hall_ed %s' % ('OK' if zero < 1e-10 and idl < 1e-6 else 'NOT THE MODEL'))
