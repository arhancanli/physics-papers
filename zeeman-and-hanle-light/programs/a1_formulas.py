"""Formulas for the light 2p -> 1s with spin, from explicit matrices.   usage: a1_formulas.py
1 numbers; 2 helicity of the line M-M' = +1; 3 Lande pattern of the D lines; 4 levels in a field of any strength; 5 Hanle effect; 6 mean over a cone."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard()
import numpy as np
from fractions import Fraction
al = 1/137.035999; s2 = np.sqrt(2); I2, I3 = np.eye(2), np.eye(3); m = np.array([1, 0, -1])
d = {1: -np.array([1, 1j, 0])/s2, 0: np.array([0, 0, 1.]), -1: np.array([1, -1j, 0])/s2}          # <s|(x,y,z)|m>
Lz = np.diag(m).astype(complex); Lp = np.zeros((3, 3), complex); Lp[0, 1] = Lp[1, 2] = s2; Lx, Ly = (Lp+Lp.conj().T)/2, (Lp-Lp.conj().T)/2j
S = [np.array([[0, 1], [1, 0]])/2, np.array([[0, -1j], [1j, 0]])/2, np.diag([.5, -.5])]
LS = sum(np.kron(L, s) for L, s in zip((Lx, Ly, Lz), S)); Jz = np.kron(Lz, I2)+np.kron(I3, S[2]); MU = np.kron(Lz, I2)+2*np.kron(I3, S[2])
D = [np.kron(np.array([[d[q][i] for q in m]]), I2) for i in range(3)]                             # 2 x 6 matrices d_i, |d| = 1
ev, U = np.linalg.eigh(LS); P32 = U[:, ev > 0] @ U[:, ev > 0].conj().T; P12 = np.eye(6)-P32
# 1
d2 = 2**17/3**10; w0 = 3/16; gam = 4/3*w0**3*d2; ry4 = 4*13.605693; hbar = 6.582119569e-16; muB = 5.7883818e-5; aB = ry4/muB
GH = gam*al**3*ry4/hbar; fs = al**2/64*ry4
print('numbers: gamma=%.6f rate=%.4e B1=%.4e Balpha=%.0f fine_GHz=%.3f fine_T=%.3f x1_mT=%.3f' % (gam, GH, aB, aB*al, fs/(hbar*2*np.pi)/1e9, fs/muB, GH*hbar/(2*muB)*1e3))
print('widthmatrix: deviation from a number %.1e' % abs(sum(x.conj().T @ x for x in D)-np.eye(6)).max())
# 2
LL = np.kron(Lz, I2); cm = [np.linalg.norm(-D[0] @ LL-1j*D[1]), np.linalg.norm(-D[1] @ LL+1j*D[0])]    # [L_z,x] = iy, [L_z,y] = -ix between p and s (L_z = 0 on s)
print('helicity: [L_z,x]=iy, [L_z,y]=-ix, and <s|r|m=+1> is parallel to (1,i,0); largest deviation %.1e' % max(cm+[np.linalg.norm(np.cross(d[1], np.array([1, 1j, 0])))]))
# 3: weights of the lines for an isotropic start, small field
def pattern(P, name):
    B = 1e-7; w, V = np.linalg.eigh(LS+B*MU); out = {}
    for a in range(6):
        if (V[:, a].conj() @ P @ V[:, a]).real < .5: continue
        e0 = .5 if name == 'D2' else -1.
        for b, wb in ((0, 1.), (1, -1.)):
            p = sum(abs(D[i][b] @ V[:, a])**2 for i in range(3)); dm = round((V[:, a].conj() @ Jz @ V[:, a]).real-(.5 if b == 0 else -.5))
            if p > 1e-9: k = (str(Fraction((w[a]-e0)/B-wb).limit_denominator(6)), 'pi' if dm == 0 else 'sigma'); out[k] = out.get(k, 0)+p/round(np.trace(P).real)
    print('pattern %s: ' % name+' '.join('%s,%s,%.4f' % (k[0], k[1], v) for k, v in sorted(out.items(), key=lambda t: float(Fraction(t[0][0])))))
pattern(P12, 'D1'); pattern(P32, 'D2')
# 4: closed formula for the six levels, zeta = 1
dev = 0
for B in (.01, .3, 1., 3., 30.):
    f = [.5+2*B, .5-2*B]+[-.25+B*M+t/2*np.sqrt((B+M)**2+2) for M in (.5, -.5) for t in (1, -1)]
    dev = max(dev, abs(np.sort(f)-np.linalg.eigvalsh(LS+B*MU)).max())
print('levels: largest deviation from the closed formula %.1e' % dev)
# 5 and 6: start from an unpolarised 1s level and light polarised along x; Gamma = 1
r = (np.arange(4000)+.5)*.01; M4 = np.arange(-3, 4, 2)/2; PM = [np.diag((abs(np.diag(Jz).real-M) < 1e-9).astype(float)) for M in M4]
def field(P, gJ, x):                                                                               # d_i c(r) for the two ground states
    B = x/(2*gJ); return [sum(np.array([np.outer(np.exp(-1j*gJ*B*M*r), D[i] @ Q @ P @ D[0].conj().T @ phi) for i in range(3)]) for M, Q in zip(M4, PM)) for phi in np.eye(2)]
def inten(vecs, F): return np.array([sum((abs(np.tensordot(v, V, 1))**2).sum(1) @ np.exp(-r)*.01 for V in F) for v in vecs])
for P, gJ, name in ((P32, 4/3, '3/2'), (P12, 2/3, '1/2')):
    for x in (0., .5, 1., 2., 5.):
        F = field(P, gJ, x); th = np.arange(8)*np.pi/8; v = inten(np.stack([np.cos(th), np.sin(th), 0*th], 1), F); A = v.mean(); z = 2*(v*np.exp(2j*th)).mean()
        print('hanle J=%s x=%.1f contrast=%.5f turn_deg=%.3f' % (name, x, abs(z)/A, np.degrees(np.angle(z))/2 if abs(z) > 1e-9 else 0))
F = field(P32, 4/3, 1.); t0 = .3; e = np.array([np.cos(t0), np.sin(t0), 0]); c = inten(e[None], F)[0]
for chi in (.4, .2, .1):
    TH, PH = np.meshgrid((np.arange(12)+.5)/12*chi, np.arange(24)*np.pi/12, indexing='ij'); n = np.stack([np.sin(TH)*np.cos(PH), np.sin(TH)*np.sin(PH), np.cos(TH)], -1).reshape(-1, 3)
    a = e-(n @ e)[:, None]*n; a /= np.linalg.norm(a, axis=1)[:, None]; W = np.sin(TH).ravel()
    print('cone chi=%.1f relative=%.4f' % (chi, ((inten(a, F)*W).sum()/W.sum()/c-1)/chi**2))
print('RESULT a1 done, MB', round(check(150)))
