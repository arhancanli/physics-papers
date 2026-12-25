"""Forecast for the control (4) of Section 9.4: which row of the last cell sees the critical force?  Floating point, constant coefficients, no part of the proof.   usage: python3 control_row.py SER.npz   (data/ser_small.npz or OUT2/ser.npz)
Model: linearization at the wave train, modes |m|<=40, all conditions of the cells 80<r<120 with the weights of the certificate for (1-Pi')L; a function that vanishes beyond r=120 and is regular inside has no part
in the 80 decaying exponents mu, that is x* int exp(mu (120-s)) force(s) ds = 0 for the left null vectors x of B(mu). For each force c, constant on the last cell: least cost of the other rows + 300 |<row,c>|^2 - |c|^2 + |<row,c>|^2.
A negative eigenvalue: the certificate should be refused with this row."""
import sys, os, resource, numpy as np
sys.path.insert(0, os.environ.get("PROGRAM2", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "program2")))
from fem2 import fall
from weight import W
ser = np.load(sys.argv[1]); N, J, om = int(ser["N"]), int(ser["J"]), float(ser["omega"]); Q, a = ser["Q"][:, 0], ser["a"][:, 0]; mq = np.arange(-N, N+1); M = 40; m = np.arange(-M, M+1); L = len(m); NT = 1024; unit = lambda v: v/np.linalg.norm(v)
def pencil(r):                                            # B(mu)=B0+mu B1+mu^2 at radius r (coefficients frozen), and a(r)
    z = r**-np.arange(J+1.) if np.isfinite(r) else np.r_[1., np.zeros(J)]; ir = 1/r if np.isfinite(r) else 0.; c = z@Q; al = a@z
    def g(c): k = np.zeros(NT, complex); k[mq % NT] = c; return (np.fft.ifft(k)*NT).real
    _, p, q = fall(g(c), g(c/(1-1j*om*mq))); i = (m[:, None]-m[None]) % NT; return (np.fft.fft(p)/NT)[i]+(np.fft.fft(q)/NT)[i]/(1-1j*om*m)+np.diag(-(al*al+ir*ir)*m**2+1j*om*m+1j*al*m*ir), np.diag(2j*al*m+ir), al
def decaying(r):
    B0, B1, al = pencil(r); la, X = np.linalg.eig(np.block([[np.zeros((L, L)), np.eye(L)], [-B0.conj().T, -B1.conj().T]])); mu = la.conj(); d = (mu.real < 0) & (np.arange(2*L) != np.argmin(np.abs(mu))); assert d.sum() == L-1
    return mu[d], (X[:L, d]/np.linalg.norm(X[:L, d], axis=0)).conj().T, al
def force(r):
    mu, x, al = decaying(r); nu = mu[:, None]+1j*al*m; A = x*np.sinh(nu*.25)/nu; return np.linalg.svd(A/np.linalg.norm(A, axis=1)[:, None])[2][-1].conj()
B0, _, k = pencil(np.inf); w_, V = np.linalg.eig(B0.conj().T); e = unit(V[:, np.argmin(np.abs(w_))]); b = unit(-2*k*m**2*Q[0][np.abs(mq) <= M]); perp = lambda v, c: unit(v-c*np.vdot(c, v)); c, c1 = force(np.inf), force(119.75)
old, new = perp(e, b), perp(e, c); print("critical force c (r=infinity): |<e,c>| %.3f, |<b,c>| %.3f with b=2k n'/|2k n'|; row orthogonal to b: |<row,c>| %.3f; row orthogonal to c: |<row,c>| %.0e, and with c computed at r=119.75: %.4f (needed: below 301^(-1/2)=%.4f)" % (abs(np.vdot(e, c)), abs(np.vdot(b, c)), abs(np.vdot(old, c)), abs(np.vdot(new, c)), abs(np.vdot(new, c1)), 301**-.5))
mu, x, _ = decaying(np.inf); t, w = np.polynomial.legendre.leggauss(40); P = np.array([np.polynomial.legendre.legval(t, [0]*n+[np.sqrt((2*n+1)/2)]) for n in range(10)]); ex = np.exp(-.25*(mu[:, None]+1j*k*m)[:, :, None]*t); F = [x*((ex*w)@P[n])*.5 for n in range(10)]
G = np.zeros((L-1, L-1), complex); far = lambda r: np.exp(mu*(120-r))[:, None]; Ec = far(119.75)*F[0]
for r in np.arange(80., 120, .5):
    out = r >= 100; g_ = min(4.**(int(round((r-100)/.5))+1), 300/.0144) if out else 1.; wt = ((W(r+.5) if out else W(r+.25))/W(120.))**2
    for n in range(10):
        if r < 119.5 or n: R = far(r+.25)*F[n]; G += (R/(np.where((np.abs(m) <= 24) & (n <= 7), .12, .18)**2*g_*wt))@R.conj().T
s = 1/np.sqrt(np.diag(G).real); ev, Z = np.linalg.eigh(G*s[:, None]*s); T = (Z.conj().T@(s[:, None]*Ec))/np.sqrt(ev)[:, None]; H = T.conj().T@T-np.eye(L)
for name, d in (("row e of the certificate", e), ("row orthogonal to b", old), ("row orthogonal to c", new), ("no row", 0*e)): print("%-26s least eigenvalues %8.3f %8.3f" % ((name,)+tuple(np.linalg.eigvalsh(H+301*np.outer(d, d.conj()))[:2])))
print("RESULT control row done (%.0f MB)" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == "darwin" else 10)))
