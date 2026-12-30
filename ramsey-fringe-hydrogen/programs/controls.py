# Floating point: the averaged four-level model on straight paths.  Evenness, what breaks it, and the size of the shift.  Nothing here is used in the proofs.
# Basis S, x, y, z.  Magnus integrator of order 4 with exact 4x4 exponentials.  P(+-) = probability S -> z at eps = +-Delta from w_0 + Z.  shift = (P(+)-P(-))/(-2 slope), slope by differences.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
guard()
import numpy as np
hb = 1.054571817e-34; w0 = 2*np.pi*1420405751.768; c = 299792458.; mue, mun = 9.2847646917e-24, 1.41060679545e-26; p, m = (mue+mun)/hb, (mue-mun)/hb; k = w0/c
wz, L, v0 = .025, 1., 1000.; b1 = np.pi/2*v0/(np.sqrt(2*np.pi)*wz*p); De = np.pi/2*v0/L; B0 = 2e-7; Z = 2*(p*B0)**2/w0; D0 = 6*wz
def zone(x, y, z):                                                       # field of one zone, terms up to rho^4 of the series
    u = z/wz; g = np.exp(-u*u/2); d2 = (u*u-1)/wz**2; d4 = (u**4-6*u*u+3)/wz**4; r2 = x*x+y*y; D1 = d2+k*k; D2 = d4+2*k*k*d2+k**4
    dD0 = -u/wz; dD1 = -(u**3-3*u)/wz**3-k*k*u/wz; return -x*(dD0/2-r2/16*dD1)*g, -y*(dD0/2-r2/16*dD1)*g, (1-r2/4*D1+r2*r2/64*D2)*g
def H(t, eps, v, o):
    x = o.get('x0', 1e-3)+o.get('vx', 0.)*(t-(D0+L/2)/v); y = 0*t; z = v*t-D0; n = len(t); B = np.zeros((n, 3), complex)
    for j, a, f in ((0, 1., 0.), (1, o.get('a2', 1.), o.get('dphi', 0.))):
        q = z-j*L; e = a*b1*(1+o.get('amp', 0.)*np.sign(eps))*np.exp(1j*(f+o.get('run', 0.)*k*q)); on = abs(q) < 8*wz; F = zone(x, y, np.clip(q, -9*wz, 9*wz))
        for i in range(3): B[:, i] += e*F[i]*on
    dB = o.get('dBz', 0.)*(np.cos(z/.05) if o.get('wave') else 1.); Bs = np.stack([o.get('dBx', 0.)*np.cos(z/.05), 0*z, B0+dB*np.ones(n)], 1); X = np.zeros((n, 4, 4), complex); full = o.get('H2', True); de = eps+(Z if full else 0.)
    for i in range(3): X[:, i+1, i+1] = -de
    X[:, 1:, 1:] += 1j*m*np.stack([np.stack([0*z, -Bs[:, 2], Bs[:, 1]], 1), np.stack([Bs[:, 2], 0*z, -Bs[:, 0]], 1), np.stack([-Bs[:, 1], Bs[:, 0], 0*z], 1)], 1)
    X[:, 1:, 0] += p/2*B; X[:, 0, 1:] += p/2*B.conj()
    if full:                                                             # H_2 = quadratic Zeeman, cross term, Bloch-Siegert and light shift
        w = w0+de; X[:, 1:, 1:] += (p*p*np.einsum('ni,nj->nij', Bs, Bs)+p*p/8*np.einsum('ni,nj->nij', B, B.conj()))/w; X[:, 0, 0] -= (p*p*(Bs**2).sum(1)+p*p/8*(abs(B)**2).sum(1))/w
        q = -p*m/2*1j*np.cross(B, Bs)/w; X[:, 1:, 0] += q; X[:, 0, 1:] += q.conj()
    return X
def P(eps, v, o, n=6000, i=None, f=None):
    T = (L+2*D0)/v; h = T/n; t = (np.arange(n)+.5)*h; g = h*np.sqrt(3)/6; A, B = H(t-g, eps, v, o), H(t+g, eps, v, o); X = (A+B)/2-1j*np.sqrt(3)*h/12*(B@A-A@B); e, V = np.linalg.eigh((X+X.conj().swapaxes(1, 2))/2)
    E = np.einsum('nij,nj,nkj->nik', V, np.exp(-1j*e*h), V.conj()); a = np.eye(4)[0]+0j if i is None else i
    for M in E: a = M@a
    return abs(np.vdot(np.eye(4)[3]+0j if f is None else f, a))**2
def shift(v, o):
    a, b = P(De, v, o), P(-De, v, o); u = .01*De; s = (P(De+u, v, o)-P(De-u, v, o)-P(-De+u, v, o)+P(-De-u, v, o))/4/u; return a, b, (b-a)/(2*s)/w0
if __name__ == '__main__':
    R = np.array; S, z = np.eye(4)[0]+0j, np.eye(4)[3]+0j; E = dict(H2=False, dBz=1e-9, dBx=5e-8, vx=1.)
    print('A. exact evenness: P(+eps)-P(-eps), eps = 0.7 Delta, transverse static field 50 nT, slanted path')
    for name, o, i, f in (('S to z', E, S, z), ('second zone 20 per cent weaker (no mirror symmetry, unequal zones)', dict(E, a2=.8), S, z), ('S + 0.4 i z to z', E, (S+.4j*z)/1.16**.5, z), ('S to (x + 2z)', E, S, R([0, 1, 0, 2])/5**.5), ('CONTROL S + z to z', E, (S+z)/2**.5, z), ('CONTROL second zone with the phase 0.5', dict(E, dphi=.5), S, z)):
        q = [P(s*.7*De, 1000., o, i=i, f=f) for s in (1, -1)]; print('   %-72s %.9f %.1e' % (name, q[0], q[0]-q[1]))
    print('B. what the hypotheses exclude (H_1 only, 1000 m/s): shift of the centre in units of w_0')
    for name, o, v in (('zones differ in phase by 1e-5 rad', dict(dphi=1e-5), 1000.), ('phase in both zones runs like 1e-4 k z', dict(run=1e-4), 1000.), ('phase in both zones runs like 2e-4 k z', dict(run=2e-4), 1000.), ('drive (1 + 1e-5) and (1 - 1e-5) at the two servo points, 900 m/s', dict(amp=1e-5), 900.), ('drive (1 + 1e-5) and (1 - 1e-5) at the two servo points, 1100 m/s', dict(amp=1e-5), 1100.)):
        print('   %-72s %+.3e' % (name, shift(v, dict(o, H2=False))[2]))
    print('   zone phase, expected dphi/(T w_0):                                       %+.3e' % (1e-5/1e-3/w0))
    print('C. the shift inside the theorem, from w_0 + Z, in units of w_0 (H_1 + H_2)')
    for v in (900., 1000., 1100.):
        ct = np.pi/4*v0/v; sh = np.tan(ct)/ct*(p*b1/2)**2*np.sqrt(np.pi)*wz/L/w0**2
        print('   v = %4.0f: dB_z = +1 nT %+.3e, dB_z = -1 nT %+.3e, wave of 1 nT %+.3e, dB = 0 %+.3e; formula of 1963 with int b^2 for c^2 l: %+.3e' % (v, *[shift(v, q)[2] for q in (dict(dBz=1e-9), dict(dBz=-1e-9), dict(dBz=1e-9, wave=1), {})], sh), flush=True)
    print('RESULT done')
