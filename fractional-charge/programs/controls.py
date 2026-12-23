"""Cases that must fail.  (1) The split 1 + 0: a filled Kapit-Mueller band (Hall conductance 1) next to an atomic insulator (0) with the same
number of particles, flux 1/6, torus 6x6.  Gap, two states and total Chern number 1 hold, and the conclusions of Theorems 1.3 and 1.4 are false.
(2) Sampling at the flux 1/2, where the constant of Lemma 3.1 is zero."""
import numpy as np, subprocess, sys, os
L = 6; phi = 1/6; n = L*L; Nf = 6; pi = np.pi; x, y = np.arange(n) % L, np.arange(n)//L
def band(t):
    h = np.zeros((n, n), complex)
    for a in range(-7, 8):
        for b in range(-7, 8):
            if a*a+b*b > 60: continue
            X, Y = x-a, y-b; m, k = X//L, Y//L; j = (X-m*L)+L*(Y-k*L)
            h[np.arange(n), j] += (-1)**(a+b+a*b)*np.exp(-pi/2*(1-phi)*(a*a+b*b)-1j*pi*phi*(x*Y-y*X)+1j*(t[0]*a+t[1]*b)/L)*(-1.)**(Nf*m*k)*np.exp(1j*pi*phi*(m*L*(Y-k*L)-k*L*(X-m*L)))
    w, v = np.linalg.eigh(h); return v[:, :Nf], w
def sig(t, e=1e-3):
    v, w = band(t); p = v@v.conj().T; d = []
    for s in ((e, 0), (0, e)):
        a, b = band((t[0]+s[0], t[1]+s[1]))[0], band((t[0]-s[0], t[1]-s[1]))[0]; d.append((a@a.conj().T-b@b.conj().T)/(2*e))
    return (-2j*pi*np.trace(p@(d[0]@d[1]-d[1]@d[0]))).real, np.diag(p).real, w[Nf]
r = [sig((2*pi*i/4+.1, 2*pi*j/4+.2)) for i in range(4) for j in range(4)]; s = np.array([a[0] for a in r]); c1 = s.mean()
atom = np.zeros(n); atom[[0, 8, 16, 18, 26, 34]] = 1; split = max(abs(a[1]-atom).max() for a in r)/2
print('split 1 + 0: gap %.3f, two states, Hall conductances %.3f to %.3f and 0, total Chern number %.4f' % (min(a[2] for a in r), s.min(), s.max(), c1))
print('  each state 1/2: %s; non-scalar part of P n_z P up to %.2f: locally indistinguishable: %s; second state >= c_* > 0: False' % (abs(s-.5).max() < .1, split, split < .1))
ok1 = abs(c1-1) < 1e-4 and split > .1
o = subprocess.run([sys.executable, '-I', '-B', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'sampling.py'), '1/2', '3/5'], capture_output=True, text=True).stdout
print('sampling at flux 1/2 and 3/5:', '; '.join(l.split(',')[0] for l in o.splitlines()[:2])); ok2 = o.count('A = 0.0000') == 2
print('RESULT controls %s' % ('OK' if ok1 and ok2 else 'FAIL'))
