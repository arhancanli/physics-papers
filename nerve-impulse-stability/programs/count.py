"""Number of zeros inside the contour from the file written by evans.py. usage: count.py FILE. Row: s0 s1 c rel N lamc e(=end point). On box i the ball (c_i, rel_i|c_i|) contains D(lam) exp(-N_i (lam-lamc_i)).
Continuous change of arg D along box i = Im N_i (e_i-e_(i-1)) + arg beta_i(e_i) - arg beta_i(e_(i-1)); at a joint beta_i/beta_(i+1) = exp(q), q = N_(i+1)(e-lamc_(i+1)) - N_i(e-lamc_i),
which fixes the integer k_i, because the two half-angles together are below pi."""
import sys, numpy as np
rows = [[float(v) for v in l.split()] for l in open(sys.argv[1])]
rows.sort(key=lambda r: (r[0], r[1])); ok = rows[0][0] == rows[0][1] == 0; keep = [rows[0]]
for r in rows[1:]:
    if r[0] > keep[-1][1] or r[4] > .8: ok = False; print('GAP or bad box', keep[-1][1], r[:5])
    if r[1] > keep[-1][1] or (r[0] == r[1] and r is rows[-1]): keep.append(r)
A = np.array(keep); c = A[:, 2]+1j*A[:, 3]; rel = A[:, 4]; N = A[:, 5]+1j*A[:, 6]; lc = A[:, 7]+1j*A[:, 8]; e = A[:, 9]+1j*A[:, 10]; total = 0.; res = []
for i in range(1, len(A)): total += (N[i]*(e[i]-e[i-1])).imag
for i in range(len(A)-1):
    qi = (N[i+1]*(e[i]-lc[i+1])-N[i]*(e[i]-lc[i])).imag; d = np.angle(c[i])-np.angle(c[i+1])-qi; k = round(d/2/np.pi); lim = np.arcsin(min(rel[i], .999))+np.arcsin(min(rel[i+1], .999)); res.append(abs(d-2*np.pi*k)/lim); total += qi+2*np.pi*k
    if abs(d-2*np.pi*k) > lim+1e-6 or lim >= np.pi: ok = False; print('inconsistent joint', i, A[i, 1])
ends = c[0].imag == 0 or abs(c[0].imag) <= rel[0]*abs(c[0]), abs(e[0].imag) < 1e-12 and abs(e[-1].imag) < 1e-12
# the end values are real, so on the branch near the centre their arguments are exactly 0 or +-pi; the change inside the first and last box is their difference
v = lambda x: 0. if x.real > 0 else np.pi*(1 if np.angle(x) > 0 else -1)
total += v(c[-1])-v(c[0]); odd = c[0].real*c[-1].real < 0
n = -total/np.pi; n = 0. if abs(n) < 5e-10 else n; print('boxes', len(A), 'contour up to s =', A[-1, 1], 'closed', bool(ends[1]), 'worst relative radius %.3f' % rel.max(), 'worst joint residual / allowed %.3f' % max(res), 'values at the ends', c[0], c[-1])
print('ACCEPTED' if ok and all(ends) and abs(n-round(n)) < 1e-6 and round(n)%2 == int(odd) and round(n) >= 0 else 'REFUSED', 'number of zeros inside the contour = %.9f' % n)
