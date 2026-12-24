# SECOND PROGRAM for the vector N(p,q)eta (floating point), written separately: the two-electron Green functions are sums over free one-electron spinors;
# no matrix inversion, no tensor products, no closed form. Points A and B of exact_vector.py.
import numpy as np
def spinors(v):                                  # orthonormal eigenvectors of alpha.v + beta: (energy, 4-vector)
    e = np.sqrt(1+v@v); sv = np.array([[v[2], v[0]-1j*v[1]], [v[0]+1j*v[1], -v[2]]]); out = []
    for k in (0, 1):
        chi = np.eye(2)[k].astype(complex); a = np.sqrt((e+1)/(2*e)); b = 1/np.sqrt(2*e*(e+1))
        out.append((e, np.concatenate([a*chi, b*(sv@chi)]))); out.append((-e, np.concatenate([-b*(sv@chi), a*chi])))
    return out
def green(v1, v2, psi):                          # (2 - h(v1) - h(v2))^{-1} psi, psi[a,b] = two-electron spinor
    r = np.zeros((4, 4), complex)
    for E1, u in spinors(v1):
        for E2, w in spinors(v2): r += (u.conj()@psi@w.conj())/(2-E1-E2)*np.outer(u, w)
    return r
def norm2(p, q, psi):
    P = p+q; z = np.zeros(3)
    x = ((green(P, z, psi)+green(-q, q, psi))/(q@q)+(green(z, P, psi)+green(p, -p, psi))/(p@p))/(P@P)
    return sum(abs(u.conj()@x@w.conj())**2 for E1, u in spinors(p) for E2, w in spinors(q) if E1 > 0 > E2)
s = np.zeros((4, 4), complex); s[0, 1] = 1/np.sqrt(2); s[1, 0] = -1/np.sqrt(2)
p = np.array([0, 0, 35/12]); ref = (12417214464/392320322265625, 4528244736/73394775390625); ok = True
for name, d, r in (('A', (.6, 0, .8), ref[0]), ('B', (1, 0, 0), ref[1])):
    v = norm2(p, 5/12*np.array(d), s); ok = ok and abs(v/r-1) < 1e-10
    print('point %s: singlet |N eta|^2 = %.12e, exact fraction of exact_vector.py = %.12e' % (name, v, r))
print('RESULT', 'ok' if ok else 'FAIL')
