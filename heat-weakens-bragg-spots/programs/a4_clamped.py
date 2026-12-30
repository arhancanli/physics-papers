"""Clamped cube (Theorem 2), classical, one component.
part 1: harmonic, exact, T = 1, Q = 1.2: mean over the atoms of |c_x - mean|, for L = 4 to 96.
part 2: V = eta^2/2 + 1.5((1+eta^2)^(1/2)-1), two blocks shifted against each other, Langevin dynamics with the same noise on the overlap: R times the mean of |psi|^2 at distance [R,2R) from the complement."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard, check
guard(200)
import numpy as np
for L in (4, 8, 12, 16, 32, 64, 96):
    x = np.arange(1, L+1); k = np.pi*x/(L+1); P = 2/(L+1)*np.sin(np.outer(x, k))**2; e = 2-2*np.cos(k); G = 1/(e[:, None, None]+e[None, :, None]+e[None, None, :])
    for i in range(3): G = np.moveaxis(np.tensordot(P, G, (1, i)), 0, i)
    c = np.exp(-1.44*G/2); print('part1 L=%d mean=%.5f centre=%.5f spread=%.5f' % (L, c.mean(), c[L//2, L//2, L//2], abs(c-c.mean()).mean())); check(200)
def force(q):
    z = np.zeros(q.shape)
    for i in range(3): pad = [(0, 0)]*3; pad[i] = (1, 1); h = np.diff(np.pad(q, pad), axis=i); z += np.diff(h+1.5*h/np.sqrt(1+h*h), axis=i)
    return z
rng = np.random.default_rng(5)
for L, s, nt in ((8, 1, 5000), (16, 2, 5000), (16, 8, 5000), (28, 4, 2600)):
    dt = 0.04; q = np.zeros((L,)*3); r = q.copy(); a = np.sqrt(2*dt); Y = 0; n = 0; x = np.arange(1, L-s+1); y = np.arange(1, L+1); t1 = np.minimum(x, L-s+1-x); t2 = np.minimum(y, L+1-y)
    t = np.minimum(t1[:, None, None], np.minimum(t2[None, :, None], t2[None, None, :]))
    for it in range(nt):
        w = rng.standard_normal((L+s, L, L)); q = q+dt*force(q)+a*w[:L]; r = r+dt*force(r)+a*w[s:]
        if it > 0.35*nt and it % 4 == 0: psi = q[s:]-r[:L-s]; Y = Y+psi*psi; n += 1
    Y = Y/n; R = 1; out = []
    while R <= t.max(): out.append('%.5f' % (R*Y[(t >= R) & (t < 2*R)].mean())); R *= 2
    print('part2 L=%d shift=%d R*mean: %s' % (L, s, ' '.join(out)), flush=True)
print('RESULT done MB=%.0f' % check(200))
