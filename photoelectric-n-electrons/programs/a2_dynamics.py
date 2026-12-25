# One-dimensional atom with TWO electrons and a quantised field: motion in time (split operator, FFT).
# H = p1^2 + p2^2 + V + sum_m w_m a_m^* a_m + 2 g (p1+p2) sum_m c_m (a_m + a_m^*), V = -2/sqrt(x1^2+1) - 2/sqrt(x2^2+1) + 1/sqrt((x1-x2)^2+1),
# 17 field modes, at most one photon.  Start: ground state of the atom and one photon with a Gaussian packet of width W.
# usage: a2_dynamics.py [csv=FILE] E,W,g ...      E = photon energy minus ionisation energy; the csv file receives the energy spectra of the last run
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import guard; guard.check()
import numpy as np, scipy.fft as sf
n, h = 216, 0.7; x = (np.arange(n)-n//2)*h; p = 2*np.pi*np.fft.fftfreq(n, h)
vn = -2/np.sqrt(x*x+1); X1, X2 = np.meshgrid(x, x, indexing='ij'); V = vn[:, None]+vn[None, :]+1/np.sqrt((X1-X2)**2+1)
P1, P2 = np.meshgrid(p, p, indexing='ij'); T = P1**2+P2**2; PP = P1+P2
F = np.fft.fft(np.eye(n), axis=0, norm='ortho'); eion, phi = np.linalg.eigh((F.conj().T@(p[:, None]**2*F)).real+np.diag(vn)); phi = phi/np.sqrt(h)
f0 = np.exp(-(np.abs(X1)+np.abs(X2)))
for dt, steps in ((0.02, 1500), (0.005, 400)):                       # ground state by imaginary time
    eV, eT = np.exp(-dt/2*V), np.exp(-dt*T)
    for i in range(steps): f0 = eV*sf.ifft2(eT*sf.fft2(eV*f0)).real; f0 /= np.sqrt((f0**2).sum())*h
E0 = (f0*(sf.ifft2(T*sf.fft2(f0)).real+V*f0)).sum()*h*h; I = eion[0]-E0
far = np.maximum(abs(X1), abs(X2))
def run(om0, width, g, Tm=26., dt=0.08, R=16., M=17):
    om = om0+np.linspace(-3*width, 3*width, M); dw = om[1]-om[0]; fm = np.exp(-(om-om0)**2/(2*width**2)); fm /= np.sqrt((fm**2).sum())
    G = np.sqrt(dw*M); gh = np.ones(M)/np.sqrt(M); a = np.zeros((M+1, n, n), complex); a[1:] = (fm*np.exp(1j*om*Tm))[:, None, None]*f0
    eV = np.exp(-1j*dt/2*(V-E0)); ph = np.exp(-1j*dt/2*np.r_[0, om])[:, None, None]; eT = np.exp(-1j*dt*T); C = np.cos(2*g*dt*G*PP); S = -1j*np.sin(2*g*dt*G*PP)
    for i in range(int(round(2*Tm/dt))):
        a *= ph*eV; b = sf.fft2(a, axes=(1, 2), overwrite_x=True)
        u = np.tensordot(gh, b[1:], axes=(0, 0)); z = b[0].copy(); b[0] = C*z+S*u; b[1:] += gh[:, None, None]*((C-1)*u+S*z); b *= eT
        a = sf.ifft2(b, axes=(1, 2), overwrite_x=True); a *= ph*eV
    out = (abs(a)**2)[:, far > R].sum()*h*h/g**2; lines = []; spec = []
    for k in range(3):                                                # ion in level k, energy of the outer electron
        amp = (a[0]*phi[:, k][:, None]*(abs(X2) > R)).sum(0)*h; w = 2*abs(np.fft.fft(amp)*h/np.sqrt(2*np.pi))**2/g**2; dq = 2*np.pi/(n*h)
        # the attraction of the ion that is still to be overcome is added to the kinetic energy
        d = 2*abs(amp)**2*h/g**2; rest = -(d/np.sqrt(x*x+1)).sum()/max(d.sum(), 1e-30)
        lines.append((w.sum()*dq, (w*p**2).sum()/max(w.sum(), 1e-30)+rest, om0-(eion[k]-E0)))
        o = np.argsort(p); q = p[o]; s = w[o]; m = q > 0; spec.append((q[m]**2, ((s+s[::-1] if n % 2 else s+np.roll(s[::-1], 1))[m])/(2*q[m]), rest))
    return out, lines, spec, abs((abs(a)**2).sum()*h*h-1)
if __name__ == '__main__':
    csv = [s[4:] for s in sys.argv[1:] if s.startswith('csv=')]
    print('E0 = %.4f   levels of the ion %s   ionisation energy %.4f' % (E0, ' '.join('%.4f' % e for e in eion[:3]), I))
    for a in [s for s in sys.argv[1:] if not s.startswith('csv=')]:
        e, w, g = map(float, a.split(',')); out, lines, spec, nn = run(I+e, w, g); guard.mem()
        print('E-I = %+.2f  g = %.3f  P_out/g^2 = %.4f  norm error %.0e' % (e, g, out, nn))
        print('    lines (weight/g^2, energy, E-(E_k-E_0)): '+'  '.join('(%.4f, %.3f, %.3f)' % l for l in lines), flush=True)
    if csv:
        with open(csv[0], 'w') as f:
            for k in range(3): f.write(''.join('%d,%.5f,%.6f\n' % (k, e+spec[k][2], s) for e, s in zip(spec[k][0], spec[k][1]) if e < 6))
    print('RESULT a2 done   memory %.0f MB' % guard.mem())
