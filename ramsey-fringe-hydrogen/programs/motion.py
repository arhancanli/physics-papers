# Test of Section 5 (floating point): motion as quantum mechanics in the plane (x, z), four levels, rotating frame, scaled units w = v = 1, kap = hbar/(M w v), much larger than in nature.
# The odd part of the fringe is compared with the first-order term in hbar/M predicted by (6.3) and Lemma 6.1, both signs of the detuning.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, rss
guard()
import numpy as np
def run(kap, sig, L, th, rho, mB, d, kk=0.36, n=48, dt=0.02):
    """kap = hbar/(M w v); returns P (all positions), classical average, both for detuning d"""
    Om = th/np.sqrt(2*np.pi); box = 12*sig; y = (np.arange(n)-n//2)*box/n; X, Z = np.meshgrid(y, y, indexing='ij'); q = 2*np.pi*np.fft.fftfreq(n, box/n); QX, QZ = np.meshgrid(q, q, indexing='ij')
    psi = np.zeros((4, n, n), complex); g = np.exp(-(X**2+Z**2)/4/sig**2); g /= np.sqrt((g**2).sum()); psi[0] = g
    cl = np.zeros((4, n, n), complex); cl[0] = 1
    D0 = 5.; T = L+2*D0; N = int(round(T/dt)); h = T/N; K = np.exp(-1j*kap/2*(QX**2+QZ**2)*h/2)
    def U(t, a):
        x = rho+X; z = t-D0+Z; S = 0; R = 0
        for c in (0, L):
            u = z-c; e = np.exp(-u*u/2); S = S+e*(1-x*x/4*(u*u-1+kk)); R = R-0.5*x*(-u*e)
        H = np.zeros((n, n, 4, 4), complex); H[..., 3, 0] = H[..., 0, 3] = Om/2*S; H[..., 1, 0] = H[..., 0, 1] = Om/2*R
        for j in (1, 2, 3): H[..., j, j] = -d
        H[..., 1, 2] = -1j*mB; H[..., 2, 1] = 1j*mB              # (i B x u)_x = -i B u_y, (i B x u)_y = i B u_x
        w, V = np.linalg.eigh(H); return np.einsum('xyij,xyj,xykj,kxy->ixy', V, np.exp(-1j*h*w), V.conj(), a), V, w
    for i in range(N):
        psi = np.fft.ifft2(K*np.fft.fft2(psi)); psi, V, w = U((i+.5)*h, psi); psi = np.fft.ifft2(K*np.fft.fft2(psi))
        cl = np.einsum('xyij,xyj,xykj,kxy->ixy', V, np.exp(-1j*h*w), V.conj(), cl)
    st = sig*np.sqrt(1+(kap*T/2/sig**2)**2); W = np.exp(-(X**2+Z**2)/2/st**2); W /= W.sum()
    return (abs(psi[3])**2).sum(), (abs(cl[3])**2*W).sum(), psi, cl
kk = .36; D0 = 5.
def paths(xe, ze, Vx, Vz, L, th, mB, d, N):
    """vectors chi(t) along straight paths with END point (xe, L+D0+ze) and velocity (Vx, Vz); arrays of paths; returns chi at all times and the step unitaries"""
    T = L+2*D0; h = T/N; Om = th/np.sqrt(2*np.pi); t = (np.arange(N)+.5)*h; n = len(xe); S = 0; R = 0
    x = xe[:, None]+Vx[:, None]*(t-T); z = L+D0+ze[:, None]+Vz[:, None]*(t-T)
    for c in (0, L):
        u = z-c; e = np.exp(-u*u/2); S = S+e*(1-x*x/4*(u*u-1+kk)); R = R+0.5*x*u*e
    H = np.zeros((n, N, 4, 4), complex); H[..., 3, 0] = H[..., 0, 3] = Om/2*S; H[..., 1, 0] = H[..., 0, 1] = Om/2*R
    for j in (1, 2, 3): H[..., j, j] = -d
    H[..., 1, 2] = -1j*mB; H[..., 2, 1] = 1j*mB
    w, V = np.linalg.eigh(H); E = np.einsum('ptij,ptj,ptkj->ptik', V, np.exp(-1j*h*w), V.conj()); c = np.zeros((n, N+1, 4), complex); c[:, 0, 0] = 1
    for i in range(N): c[:, i+1] = np.einsum('pij,pj->pi', E[:, i], c[:, i])
    return c, E, h
def first(xe, ze, L, th, mB, d, N=3000, e=.02):
    """classical probability |a|^2 and the coefficient of kap at the end point (xe, ze)"""
    X, Z, VX, VZ = [], [], [], []; add = lambda a, b, c, f: (X.append(xe+a), Z.append(ze+b), VX.append(c), VZ.append(1+f)); q = e/(L+2*D0)*1.0
    add(0, 0, 0, 0); [add(*s) for s in ((e, 0, 0, 0), (-e, 0, 0, 0), (0, e, 0, 0), (0, -e, 0, 0))]                                   # 1..4: Laplace
    for i in range(2):                                                                                                         # 5..: d_a (conj a d_Va a) by differences
        for s in (1, -1):
            o = (s*e, 0) if i == 0 else (0, s*e)
            add(*o, 0, 0); [add(*o, *( (r*q, 0) if i == 0 else (0, r*q))) for r in (1, -1)]
    c, E, h = paths(*[np.array(a, float) for a in (X, Z, VX, VZ)], L, th, mB, d, N); a = c[:, -1, 3]; lap = (c[1]+c[2]+c[3]+c[4]-4*c[0])/e**2
    div = 0
    for i in range(2):
        for j, s in enumerate((1, -1)): b = 5+6*i+3*j; div += s*np.conj(a[b])*(a[b+1]-a[b+2])/(2*q)/(2*e)
    xi = np.zeros(4, complex)
    for i in range(N): xi = E[0, i]@xi+1j/2*h*(lap[i]+lap[i+1])/2                                                                  # (i d_t - h) xi = -(1/2) Laplace chi
    return abs(a[0])**2, 2*(np.conj(a[0])*xi[3]).real, -div.imag
if __name__ == '__main__':
    gx, gw = np.polynomial.hermite_e.hermegauss(5); gw = gw/gw.sum()
    for kap, sig, L, th, rho, mB in ((1e-3, .15, 10., np.pi/2, .3, .4), (1e-3, .15, 10., 1.2, 0., .4), (5e-4, .2, 6., 1.0, .2, .7)):
        d = np.pi/2/L; o = []
        for dd in (d, -d):
            q = run(kap, sig, L, th, rho, mB, dd); s = np.zeros(3)
            for a, wa in zip(gx, gw):
                for b, wb in zip(gx, gw): s += wa*wb*np.array(first(rho+sig*a, sig*b, L, th, mB, dd))
            o.append((q[0]-q[1], kap*s[1], kap*s[2]))
        print('kap %.0e sigma %.2f L %g theta %.2f rho %.1f: P_quantum - P_paths: %.3e %.3e | predicted recoil + Weyl: %.3e %.3e (recoil %.2e %.2e, Weyl %.2e %.2e) | odd parts %.3e predicted %.3e' % (kap, sig, L, th, rho, o[0][0], o[1][0], sum(o[0][1:]), sum(o[1][1:]), o[0][1], o[1][1], o[0][2], o[1][2], o[0][0]-o[1][0], sum(o[0][1:])-sum(o[1][1:])), flush=True)
    print('RESULT done')
