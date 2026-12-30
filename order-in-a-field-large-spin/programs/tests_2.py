# tests_2.py: written separately from tests_1.py. Full matrices, seven vertex-transitive graphs with 8 or 9 sites (rings, tori and a cube,
# some with couplings to second and third neighbours, most of them not bipartite), five fields, three sources: 105 systems at D = 1.
# Tests: Lemma 4.1 also at imaginary times t > 0, Lemma 4.2 (tail and variance) with arbitrary weights and for removal, Lemma 4.3, 4.4, 4.5, formulas (4.5), (4.6),
# the identity used in Lemma A.3. No part of the proof.
# usage: python3 -I tests_2.py [control]     control: coupling D = 2.5 outside the allowed range; the covariance inequality must fail
import sys, itertools
import numpy as np
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
rng = np.random.default_rng(20261225)
def ham(N, edges, mu, lam, D):
    dim = 1 << N; s = np.arange(dim); H = np.zeros((dim, dim)); n = [(s >> x) & 1 for x in range(N)]; d = np.zeros(dim)
    for x, y in edges:
        d += 2*D*(n[x]-.5)*(n[y]-.5); w = np.where(n[x] != n[y])[0]; H[w, w ^ ((1 << x) | (1 << y))] -= 1
    for x in range(N): d -= mu*n[x]; H[s, s ^ (1 << x)] -= lam
    H[s, s] += d; return H, n
def torus(dims, R):
    P = list(itertools.product(*map(range, dims))); E = set()
    for i, a in enumerate(P):
        for j, b in enumerate(P):
            if i < j and all(min((p-q) % L, (q-p) % L) <= R for p, q, L in zip(a, b, dims)): E.add((i, j))
    return len(P), sorted(E)
graphs = [torus((8,), 1), torus((8,), 2), torus((9,), 3), torus((3, 3), 1), torus((4, 2), 1), torus((9,), 1), torus((2, 2, 2), 1)]
low = {k: 9. for k in ('covariances t=0', 'covariances t>0', '<Y e^(-tA) Y> >= 0', 'insertion, removal', 'variance', 'Laplace form', 'base m^2', 'base zeta', 'energy bound', 'exchange')}
eq = {k: 0. for k in ('energy identity', 'formula (4.5)', 'formula (4.6)', 'row sum of chi')}
def least(k, v): low[k] = min(low[k], float(v))
def most(k, v): eq[k] = max(eq[k], float(v))
D = 2.5 if CONTROL else 1.0; g = 1/6; count = 0
for N, E in graphs:
    z = 2*len(E)/N; s = np.arange(1 << N)
    for z0 in (0., .2, -.5, .8, .95):
        for lz in (.01, .1, 1.):
            mu = 2*z*z0; lam = lz*z; H, n = ham(N, E, mu, lam, D); ev, U = np.linalg.eigh(H); E0 = ev[0]; psi = np.abs(U[:, 0]); count += 1
            sg = [2*n[x]-1 for x in range(N)]
            Y = np.array([sg[x]*psi[s ^ (1 << x)] for x in range(N)])          # Y_x psi = i Y[x]
            Rp = np.array([psi[s ^ (1 << x)] for x in range(N)]); Zp = np.array([sg[x]*psi for x in range(N)]); m = Rp[0] @ psi; ze = Zp[0] @ psi
            cY, cR, cZ = Y @ U, Rp @ U, Zp @ U
            for t in (0., .05/z, .5/z, 3./z):
                w = np.exp(-t*(ev-E0)); YY = (cY*w) @ cY.T; off = ~np.eye(N, dtype=bool) if t == 0 else np.ones((N, N), dtype=bool)
                least('<Y e^(-tA) Y> >= 0', YY[off].min())
                for a in (0., .7, np.pi/2, 2.2):
                    for b in (0., 1.1, np.pi/2):
                        A = np.cos(a)*cR+np.sin(a)*cZ; Bb = np.cos(b)*cR+np.sin(b)*cZ
                        C = (A*w) @ Bb.T-(np.cos(a)*m+np.sin(a)*ze)*(np.cos(b)*m+np.sin(b)*ze)
                        least('covariances t=0' if t == 0 else 'covariances t>0', (YY-np.abs(C))[off].min())
            YY = Y @ Y.T; RR = Rp @ Rp.T; ZZ = Zp @ Zp.T; tt = np.mean([YY[x, y] for x, y in E])
            if CONTROL: continue
            least('base m^2', m*m-(1-ze*ze-3*tt)); qq = np.linspace(-1+1e-9, 1-1e-9, 100001)
            zm = qq[(z/4*(2*qq*qq-1)-mu*(1+qq)/2-lam*np.sqrt(1-qq*qq)).argmin()]; least('base zeta', np.sqrt(1.5*tt)-abs(ze-zm)+2e-5)
            P = psi**2; ins = np.array([np.where(n[x] == 0, psi[s ^ (1 << x)]/psi, 0) for x in range(N)]); rem = np.array([np.where(n[x] == 1, psi[s ^ (1 << x)]/psi, 0) for x in range(N)])
            for tr in range(6):
                f = rng.random(N)*(rng.random(N) < .7)
                if f.sum() == 0: continue
                f /= f.sum(); tf = f @ YY @ f
                for A, zz in ((ins, ze), (rem, -ze)):
                    T = tf+zz*(f*f).sum(); qg = max((1-2.211*g)**2/4, (1-2*g)**2/(2+2*2**.5)); W1 = f @ A; least('variance', T/2-m*m*(f*f).sum()/4-(P*W1**2).sum()+(P*W1).sum()**2+1e-14)
                    p = P[f @ A <= g*m].sum()
                    if p > 0: least('insertion, removal', -qg*m*m/T-np.log(p))
                    for sv in (.3, 1., 3.): least('Laplace form', -sv*m+(1+2**.5)/2*sv*sv*T-np.log((P*np.exp(-2*sv*(f @ A))).sum()))
                fc = f*np.exp(2j*np.pi*rng.random(N)*(tr % 2)); v = 1j*(fc @ Y); e4 = (v.conj() @ (H @ v)).real-E0*(v.conj() @ v).real
                rhs = sum(abs(fc[x]+fc[y])**2*(RR[x, y]-ZZ[x, y]) for x, y in E)+(abs(fc)**2).sum()*(mu*ze+2*lam*m); most('energy identity', abs(e4-rhs)/z)
                eps = np.sqrt(1.5*tt)+lz*abs(z0)/np.sqrt(1-z0**2); least('energy bound', (2*z*(1+eps+2*tt+lz)*(abs(fc)**2).sum()-e4)/z)
                u = rng.normal(size=1 << N)+1j*rng.normal(size=1 << N); vv = u*psi; ee = (vv.conj() @ (H @ vv)).real-E0*(abs(vv)**2).sum(); r = 0.; r2 = 0.
                for x, y in E:
                    w = np.where((n[x] == 0) & (n[y] == 0))[0]; r += (P[w]*ins[x][w]*ins[y][w]*abs(u[w | (1 << x)]-u[w | (1 << y)])**2).sum()
                for x in range(N):
                    w = np.where(n[x] == 0)[0]; r += lam*(P[w]*ins[x][w]*abs(u[w | (1 << x)]-u[w])**2).sum(); r2 += f[x]*1j*(P[w]*ins[x][w]*(u[w | (1 << x)]-u[w]).conj()).sum()
                most('formula (4.5)', abs(ee-r)/abs(ee)); most('formula (4.6)', abs(vv.conj() @ (1j*(f @ Y))-r2))
            c = cY.T; chi = (c[1:, :].T/(ev[1:]-E0)) @ c[1:, :]; most('row sum of chi', np.abs(chi.sum(1)-m/(2*lam)).max()*lam); Ds = 2*(2*z+lam)
            for x, y in E[:3]:
                w = np.where(n[x] != n[y])[0]; ra = psi[w ^ ((1 << x) | (1 << y))]/psi[w]
                for k in range(1, 14): least('exchange', 32*Ds**2*k**4*4.0**-k-P[w][ra <= 1/(8*Ds*k*k)].sum())
# identity of Lemma A.3: random points of the right half-plane
r = rng.exponential(size=(4000, 4))+1j*rng.normal(size=(4000, 4))*3; a1, a2, b1, b2 = r.T; c = rng.exponential(size=4000); k = 1+a2*b2
Yp = b1*k+c*(b1+b2); X = k+c*a2*(b1+b2); v1, v2, v3 = b1.conj(), b2, a2
F = v1.real*(1-v2.imag*v3.imag)**2+v2.real*(1-v1.imag*v3.imag)**2+v3.real*(v1.imag-v2.imag)**2+2*v1.real*v2.real*v3.real
T = v1.real*(1+abs(v2*v3)**2)+v2.real*(1+abs(v1*v3)**2)+v3.real*(abs(v1)**2+abs(v2)**2)+2*(v1*v2*v3).real
lhs = (Yp*X.conj()).real; mid = abs(k)**2*b1.real+c**2*abs(b1+b2)**2*a2.real+c*T
eq['Lemma A.3, identity'] = np.max(abs(lhs-mid)/(1+abs(mid))); low['Lemma A.3, lower bound'] = np.min((T-F)/(1+T)); low['Lemma A.3, positive'] = np.min(F)
G = (1+a1*b1)*k+c*(a1+a2)*(b1+b2); eq['Lemma A.3, G = X + a1 Y'] = np.max(abs(G-X-a1*Yp)/(1+abs(G)))
print('systems', count)
for q in (low, eq):
    for k_, v in q.items():
        if not (CONTROL and v == 9.): print('  %-28s %s %.3e' % (k_, 'smallest margin' if q is low else 'largest error  ', v))
bad = [k_ for k_, v in low.items() if v < -1e-9]+[k_ for k_, v in eq.items() if v > 1e-7]
if CONTROL: print('RESULT CONTROLS REFUTED' if 'covariances t=0' in bad else 'RESULT CONTROL SURVIVED (WRONG)')
else: print('RESULT PASS' if not bad else 'RESULT VIOLATION '+str(bad))
