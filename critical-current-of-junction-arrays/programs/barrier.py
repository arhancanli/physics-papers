"""Section 8: the potential barrier of one vortex ring at fixed twist q does not grow with the size (floating point). V = sum(1-cos phi), cube of N^3 sites."""
import numpy as np
xs, wx = np.polynomial.legendre.leggauss(48); ph = (np.arange(96)+.5)*2*np.pi/96
def half_solid_angle(R, rho, z):          # disc of radius R, point at distance rho from the axis and height z > 0
    s = R*(xs+1)/2; w = wx*R/2; out = np.zeros(len(rho))
    for c in np.cos(ph): out += (w*s*z[:, None]/(s*s+rho[:, None]**2+z[:, None]**2-2*s*rho[:, None]*c)**1.5).sum(1)
    return out*np.pi/96
res = {}
for N in (24, 32, 48):
    c = np.arange(N)-N//2; x1 = c+.5; X, Y, Z = np.meshgrid(x1, c, c, indexing='ij', sparse=True); r2 = Y**2+Z**2
    key = (np.abs(X)*2).astype(int)*100000+r2; u, inv = np.unique(key, return_inverse=True); inv = inv.reshape((N,)*3); z = (u//100000)/2; rho = np.sqrt(u % 100000)
    r = np.sqrt(rho**2+z**2)/N; cut = np.where(r < .25, 1, np.where(r > .45, 0, np.cos(np.pi/2*np.clip((r-.25)/.2, 0, 1))**2)); sg = np.sign(X)
    for q in (.6, 1.0, 1.3):
        top, end, Rt = 0., None, 0
        for R in np.arange(.1, .25*N, .1 if N < 48 else .2):
            e = half_solid_angle(R, rho, z)*cut; eta = e[inv]*sg
            dV = sum((np.cos(q*(a == 0))-np.cos(q*(a == 0)+np.roll(eta, -1, a)-eta)).sum() for a in range(3))
            if dV > top: top, Rt = dV, R
            if dV < -1: end = R; break
        res[N, q] = top; print(f'N={N} q={q}: highest point {top:.2f} J at R={Rt:.1f}; lower than the start by J at ' + (f'R={end:.1f}' if end else 'no R below N/4'), flush=True)
ok = all(abs(res[32, q]-res[48, q]) < .06*res[48, q] for q in (1.0, 1.3))
print('barrier the same for N = 32 and 48 within 6 per cent at q = 1.0 and 1.3:', 'ALL OK' if ok else 'FAILED')
