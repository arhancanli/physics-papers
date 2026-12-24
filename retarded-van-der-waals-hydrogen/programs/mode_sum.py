# A second method for the constants, without the Euclidean formulas of the paper: zero-point energy (1/2) tr sqrt(M) of the complete
# quadratic Hamiltonian in Coulomb gauge, (p + A/c)^2/2 with A^2 and the instantaneous dipole-dipole term, form factor exp(-k^2/2), 320 field modes.
# I: two electric oscillators against -V_0. II: one electric and one magnetic oscillator against the electric-magnetic term. Floating point.
import math
import numpy as np
def nodes(kmax, panels, n=20):
    x, w = np.polynomial.legendre.leggauss(n); e = np.linspace(0, kmax, panels+1)
    return np.concatenate([(p+q)/2+(q-p)/2*x for p, q in zip(e[:-1], e[1:])]), np.concatenate([(q-p)/2*w for p, q in zip(e[:-1], e[1:])])
j0 = lambda z: np.sinc(z/np.pi)
j1 = lambda z: np.where(z < 1e-3, z/3-z**3/30, (np.sin(z)-z*np.cos(z))/np.maximum(z, 1e-30)**2)
zp = lambda M: 0.5*np.sum(np.sqrt(np.linalg.eigvalsh(M)))
k, w = nodes(6.0, 16); s2 = (2/np.pi)*k**2*np.exp(-k**2)*w; w0 = 0.471404520791; a0 = 1/w0**2; ok = True
gl, gw = np.polynomial.legendre.leggauss(300)
def V0(R, c):
    s = c/R; o = s*(1+gl)/(1-gl); u = o*R/c
    return float(np.sum(gw*2*s/(1-gl)**2/(w0**2+o*o)**2*np.exp(-2*u)*(u**4+2*u**3+5*u*u+6*u+3)))/(math.pi*R**6)
def electric(R, c):
    z = k*R; tot = 0
    for Gx, D, m in ((j0(z)-j1(z)/z, 1/R**3, 2), (2*j1(z)/z, -2/R**3, 1)):
        for sg in (1, -1, 0, 0):
            K = w0**2+sg*D; g = np.sqrt(s2*(2/3+sg*Gx)); M = np.zeros((len(k)+1,)*2)
            M[0, 0] = K; M[0, 1:] = M[1:, 0] = math.sqrt(K)*g; M[1:, 1:] = np.diag((c*k)**2)+np.outer(g, g); tot += m*(1 if sg else -1)*zp(M)
    return tot
print('I   E(R)-2E_1 of two electric oscillators, relative difference to -V_0')
for c in (1., 3., 10., 30.):
    row = [(R, -electric(R, c)/V0(R, c)-1) for R in (8., 12., 20.)]; ok &= all(abs(q) < 0.015 for _, q in row)
    print(f'  c = {c:3.0f}: '+', '.join(f'R = {R:.0f}: {q:+.1e}' for R, q in row))
def mixed(R, c, g=1.0, O=1.5):
    n = len(k); X = -k*j1(k*R); ee = 2/3*np.ones(n); mm = 2*k*k/3; tot = 0
    for on in (1, 0):
        l11 = np.sqrt(ee); l21 = on*X/l11; l22 = np.sqrt(mm-l21**2); r = np.sqrt(s2)
        ge = np.concatenate([r*l11, 0*k]); gm = np.concatenate([r*l21, r*l22]); M = np.zeros((2*n+2,)*2)
        M[0, 0] = w0**2; M[0, 2:] = M[2:, 0] = w0*ge; M[1, 1] = O*O; M[1, 2:] = M[2:, 1] = -g*gm
        M[2:, 2:] = np.diag(np.tile((c*k)**2, 2))+np.outer(ge, ge); tot += (1 if on else -1)*zp(M)
    s = c/R; o = s*(1+gl)/(1-gl); u = o*R/c                      # formula: (1/(pi R^6)) int u^2(1+u)^2 e^-2u a_E(iw) a_M(iw) dw
    Se = np.array([np.sum(s2*ee/((c*k)**2+q*q)) for q in o]); Sb = np.array([np.sum(s2*mm/((c*k)**2+q*q)) for q in o])
    f = float(np.sum(gw*2*s/(1-gl)**2*u*u*(1+u)**2*np.exp(-2*u)/(w0**2+o*o*(1+Se))*g*g/(O*O+o*o-g*g*Sb)))/(math.pi*R**6*c*c)
    return 2*tot, f
print('II  electric against magnetic oscillator: (mode sum)/(formula); it is positive (repulsion for a_M > 0) and tends to 1 like 1+O(R^-2)')
for c in (1., 2.):
    row = [(R, (lambda p: p[0]/p[1])(mixed(R, c))) for R in (8., 12., 16., 24.)]; ok &= abs(row[-1][1]-1) < 0.02 and all((q-1)*R*R < 12 for R, q in row)
    print(f'  c = {c:3.0f}: '+', '.join(f'R = {R:.0f}: {q:.4f}' for R, q in row))
print('RESULT ok' if ok else 'RESULT fail')
