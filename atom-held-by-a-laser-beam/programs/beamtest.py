# Tests of the beam (floating point): closed form against direct integration over plane waves, Maxwell, power, sup of the field, quadratic bound, second moment of the energy.
import numpy as np, sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard()
import beam
from numpy.polynomial.legendre import leggauss
r = beam.trap(verbose=False, be=list(beam.WEIGHTS)); s = float(r['s'].b); b = 1.0; k = s       # lengths in units of b
c, wc = leggauss(160); nf = 96; ph = 2*np.pi*(np.arange(nf)+.5)/nf; C, PH = np.meshgrid(c, ph, indexing='ij'); W = (wc[:, None]*np.ones(nf)*2*np.pi/nf)
S = np.sqrt(1-C*C); n = np.array([S*np.cos(PH), S*np.sin(PH), C]); e = np.array([C*np.cos(PH)**2+np.sin(PH)**2, -(1-C)*np.cos(PH)*np.sin(PH), -S*np.cos(PH)]); a = (1+C)*np.exp(s*(C-1))*e
def direct(R): return (a*np.exp(1j*k*np.tensordot(R, n, 1))*W).sum((1, 2))
def closed(R):
    Z = np.array([R[0], R[1], R[2]-1j]); z = k*np.sqrt((Z*Z).sum()+0j); sn, cs = np.sin(z), np.cos(z); j0 = sn/z; j1 = (sn/z-cs)/z**2; j2 = ((3/z**2-1)*sn/z-3*cs/z**2)/z**2       # j1/z, j2/z^2
    return 4*np.pi*np.exp(-s)*(np.array([j0-j1, 0, 0])+k*k*Z*Z[0]*j2+1j*k*j1*np.array([Z[2], 0, -Z[0]]))
rng = np.random.default_rng(1); E0 = direct(np.zeros(3))[0].real
print('E(0): direct %.10f, pi J2 %.10f; largest |closed - direct|/E0 at 200 points: %.1e' % (E0, math.pi*(4/s-4/s**2+2/s**3), max(np.linalg.norm(closed(R)-direct(R)) for R in rng.normal(size=(200, 3))*[.4, .4, 1.5])/E0))
top = max(np.linalg.norm(closed(R)) for R in rng.normal(size=(20000, 3))*[.1, .1, .5])/E0; print('largest |E|/E0 at 20000 points near the focus: %.6f' % top)
out = 0; g = math.sqrt(r['g2'])
for _ in range(60000):
    sg, et = abs(rng.normal())*4, rng.uniform(-1, 1)
    if rng.random() < .5: et = .9-abs(rng.normal())*.03
    if sg <= 4 and abs(et) >= .9: sg = 4+rng.exponential(1)
    rho = math.sqrt((sg*sg+1)*(1-et*et)); f = rng.uniform(0, 2*np.pi); out = max(out, np.linalg.norm(closed(np.array([rho*math.cos(f), rho*math.sin(f), sg*et])))/E0)
print('outside the region: largest |E|/E0 found %.4f, bound %.4f' % (out, g))
# power through the focal plane from the fields, S_z = (1/2 Z0) Re(E x conj(cB))_z with cB from n x a
def cB(R): return (np.cross(n, a, axis=0)*np.exp(1j*k*np.tensordot(R, n, 1))*W).sum((1, 2))
x, wx = leggauss(60); rr = (x+1)/2*1.6; wr = wx*.8; pw = 0
for ri, wi in zip(rr, wr):
    for f in (0.3, .3+np.pi/2, .3+np.pi/4, .3+3*np.pi/4):
        R = np.array([ri*math.cos(f), ri*math.sin(f), 0.]); pw += wi*ri*2*np.pi/4*np.cross(direct(R), np.conj(cB(R)))[2].real/2
print('power: flux through the plane z = 0 / formula = %.6f' % (pw/((2*np.pi/k)**2/2*2*np.pi*(4/(2*s)-4/(2*s)**2+2/(2*s)**3))))
# second moment of K + X in the start state, by quadrature of the closed form
Ox, Oz, U0 = (float(r[a].b) for a in ('Ox_uK', 'Oz_uK', 'depth_uK')); bum = float(r['b_um'].b); sx, sz = float(r['sigma_x_um'].b)/bum, float(r['sigma_z_um'].b)/bum
from numpy.polynomial.hermite_e import hermegauss
h, wh = hermegauss(16); wh = wh/wh.sum(); X = lambda R: U0*(1-(np.abs(closed(R))**2).sum()/E0**2)
# in units uK: P_a^2/2M on the Gaussian: K psi = sum_a (O_a/2)(1 - y_a^2/2) psi with y = x/sigma (sigma^2 = 1/(2MO)); (K+X) psi exact pointwise
m2 = xx = qv = 0; viol = 0
for i, xi in enumerate(h):
    for j, yj in enumerate(h):
        for l, zl in enumerate(h):
            w = wh[i]*wh[j]*wh[l]; kx = Ox/2*(1-xi*xi/2)+Ox/2*(1-yj*yj/2)+Oz/2*(1-zl*zl/2); xv = X(np.array([xi*sx, yj*sx, zl*sz])); qq = Ox/4*(xi*xi+yj*yj)+Oz/4*zl*zl
            m2 += w*(kx+xv)**2; xx += w*xv*xv; viol = max(viol, xv-qq)
print('|(K+X)psi_0|: by quadrature %.3f uK, bound of beam.py %.3f uK; largest X - Q: %.1e uK (must be <= x00 = %.2f)' % (math.sqrt(m2), float(r['y0_uK'].b), viol, float(r['x00_uK'].b)))
I = lambda *R: (np.abs(closed(np.array(R)))**2).sum()/E0**2; h = 1e-3; al, kk, MM = float(r['al'].b), s, float(beam.MT.b)
for nm, d in (('x', (1, 0, 0)), ('y', (0, 1, 0)), ('z', (0, 0, 1))):       # X = U0 (1-I); X'' in uK/b^2 -> period
    d = np.array(d); c = -U0*(I(*(h*d))+I(*(-h*d))-2*I(0, 0, 0))/h**2; EK = float(beam.EK.b)*1e6; w = math.sqrt(c/EK*(float(beam.A0.b)/(bum*1e-6))**2/MM); print('true period along %s by finite differences: %.4f us (interval program %.4f)' % (nm, 2*math.pi/w*float(beam.TA.b)*1e6, float(r['t'+nm].b)))
for nm, d in (('x', (1, 0, 0)), ('y', (0, 1, 0))):
    d = np.array(d); a, c = .1, .8
    for _ in range(50): m = (a+c)/2; a, c = (m, c) if I(*(m*d)) > math.exp(-2) else (a, m)
    print('intensity falls to e^-2 along %s at %.4f um' % (nm, a*bum))
print('peak intensity %.4g W/m^2, paraxial formula 2P/(pi w^2) %.4g W/m^2' % (float(r['E0_SI'].b)**2/2/376.730313, 2/math.pi*1e12))
print('RESULT beamtest done')
