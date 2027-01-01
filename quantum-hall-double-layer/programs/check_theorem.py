"""Exact diagonalisation on torus and sphere against Theorem A. Usage: check_theorem.py [long]"""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from bilayer import *
from math import comb
long = 'long' in sys.argv; bad = 0; ctrl = []
def test(name, ok):
    global bad
    bad += not ok; print(('ok    ' if ok else 'FAILED')+' '+name)
def torus(D, N1, N2, ds, asp=1.0, sign=1.0, show=True):
    Q = quads(D, D); sec = []; V11 = V2_torus(D, coul(0), asp=asp); rows = []
    for K in range(D):
        st = basis(D, N1, N2, K); sec.append((st, pattern(st, Q)))
    K0 = D*(D-1)//2 % D
    for d in ds:
        am = amp(Q, D, V11, V2_torus(D, coul(d, sign), asp=asp)); lev = []; ov = None
        for K, (st, p) in enumerate(sec):
            w, v = low(ham(st, p, am)); lev += [(w[0], K), (w[1], K)]
            if K == K0 and N1+N2 == D: ov = abs(s111(st, D) @ v[:, 0])
        lev.sort(); rows.append((d, lev[0][1], lev[1][0]-lev[0][0], ov, lev[0][0], lev[1][1]))
        if show: print(f'  d {d:5.1f}  momentum {lev[0][1]} (111: {K0})  next level +{lev[1][0]-lev[0][0]:.3e} at momentum {lev[1][1]}  overlap {ov if ov is None else round(ov, 4)}', flush=True)
    guard(); return rows, K0
def sphere(D, N1, N2, ds):
    Q = quads(D, D, sphere=True); tot = D*(D-1)//2; st = basis(D, N1, N2, Lz=tot); p = pattern(st, Q); up = basis(D, N1, N2, Lz=tot+1)
    k = np.arange(D-1); Lp = np.zeros((D, D)); Lp[k+1, k] = np.sqrt((k+1)*(D-1-k)); LP = one_body(st, Lp, 0, up)+one_body(st, Lp, D, up); f = s111(st, D); rows = []
    V11, _ = V2_sphere(D, 0.0)
    for d in ds:
        V12, vl = V2_sphere(D, d); w, v = low(ham(st, p, amp(Q, D, V11, V12))); g = v[:, 0]
        rows.append((d, float(np.sum((LP@g)**2)), w[1]-w[0], abs(f@g), min(vl), w[0]))
        print(f'  d {d:5.1f}  L(L+1) {rows[-1][1]:.1e}  next level +{w[1]-w[0]:.3e}  overlap {abs(f@g):.4f}', flush=True)
    guard(); return rows
# 0. the interaction tensor: at d = 0 the filled level of one species and the 3+3 and 4+4 ground states have the same energy
for D in (6, 8):
    V = V2_torus(D, coul(0)); full = sum(V[a, b, a, b]-V[a, b, b, a] for a in range(D) for b in range(a)).real
    r, _ = torus(D, D//2, D//2, [0.0], show=False); test(f'torus D={D}, d=0: energy per electron {r[0][4]/D:.6f} = filled level {full/D:.6f}, overlap 1', abs(r[0][4]-full) < 1e-9 and abs(r[0][3]-1) < 1e-9)
V, vl = V2_sphere(6, 0.0); test('sphere, d=0: all Legendre coefficients equal 1/R', max(abs(np.array(vl)*np.sqrt(2.5)-1)) < 1e-6)
ds = [.1, .5, 1, 1.5, 2, 3, 5, 7, 10]
for D, N1, N2, asp in [(6, 3, 3, 1), (6, 2, 4, 1), (7, 3, 4, 1), (8, 4, 4, 1), (8, 3, 5, 1), (8, 4, 4, .6)]+([(10, 5, 5, 1)] if long else []):
    print(f'torus D={D}, {N1}+{N2} electrons, aspect {asp}, lower bound {comb(D, N1)**-.5:.4f}')
    r, K0 = torus(D, N1, N2, [1, 2, 5] if D == 10 else ds, asp)
    res = [x for x in r if x[2] > 1e-12]
    test(f'momentum of 111 and overlap above the bound in {len(res)} of {len(r)} rows (others: spacing below 1e-12)', all(x[1] == K0 and x[3] >= comb(D, N1)**-.5 for x in res))
for D, N1, N2 in [(6, 3, 3), (8, 4, 4), (8, 3, 5)]:
    print(f'sphere 2S={D-1}, {N1}+{N2} electrons, lower bound {comb(D, N1)**-.5:.4f}'); r = sphere(D, N1, N2, ds)
    test('L = 0, unique, overlap above the bound', all(x[1] < 1e-8 and x[2] > 1e-10 and x[3] >= comb(D, N1)**-.5 for x in r))
print('large distance, D=8, 4+4: spacing * exp(4 (2 pi/L) d)'); g = 4*2*np.pi/np.sqrt(16*np.pi)
r, _ = torus(8, 4, 4, [3, 4, 5, 6, 7], show=False); y = [x[2]*np.exp(g*x[0]) for x in r]; print('  ', [float(round(z, 4)) for z in y]); test('goes to a constant: the two lowest levels approach like exp(-3.54 d)', abs(y[-1]/y[-2]-1) < .1)
print('large distance: overlap against sqrt(g / number of states), g = ground states of one layer alone')
for geo, D, N, d in [('torus', 6, 3, 8), ('torus', 8, 4, 6), ('sphere', 6, 3, 60), ('sphere', 8, 4, 60)]:
    if geo == 'torus': e = np.sort(np.concatenate([low(ham(s, pattern(s, quads(D, D)), amp(quads(D, D), D, V2_torus(D, coul(0)), V2_torus(D, coul(0)))), 6)[0] for s in [basis(D, N, 0, K) for K in range(D)]])); x = torus(D, N, N, [d], show=False)[0][0][3]
    else: V, _ = V2_sphere(D, 0.0); s = basis(D, N, 0); e = low(ham(s, pattern(s, quads(D, D, sphere=True)), amp(quads(D, D, sphere=True), D, V, V)), 20)[0]; x = sphere(D, N, N, [d])[0][3]
    g = int(np.sum(e-e[0] < 1e-9)); test(f'{geo} D={D}: g = {g}, overlap {x:.4f}, limit {(g/comb(D, N))**.5:.4f}', abs(x-(g/comb(D, N))**.5) < .004)
print('controls, must fail')
r, K0 = torus(8, 3, 3, ds); ks = {x[1] for x in r}; c1 = len(ks) > 1 or r[0][2] < 1e-10
r, K0 = torus(8, 4, 4, [.5, 1, 2, 3], sign=-1.0); c2 = any(x[3] < comb(8, 4)**-.5 for x in r)
test(f'3+3 electrons at D=8 change their momentum with d: {sorted(ks)}', c1); test(f'attraction between the layers: overlap {min(x[3] for x in r):.4f} falls below the bound {comb(8, 4)**-.5:.4f}', c2)
print(f'peak {peak():.0f} MB'); print('ALL PASSED' if not bad else f'{bad} FAILED'); sys.exit(bad > 0)
