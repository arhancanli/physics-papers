# one stage in its own process: "fit n D file" or "cert n file out"
import sys, os, json, time; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
if sys.argv[1] == 'fit':
    import h2_fit as F
    n, D, name = int(sys.argv[2]), int(sys.argv[3]), sys.argv[4]; R = n/64
    z1 = 1.5 if R < .8 else 1.25 if R < 1.3 else 1.05; g = (.25+.82*R) if R < 1 else 1.14+(R-1)*.75
    best = round(max(((F.fit(R, a, 4, 2, 400000, 3, z1)[3] or -9, a) for a in (g*.88, g, g*1.12)))[1], 3)
    F.save(name, R, best, D, 2, 1000000, z1)
elif sys.argv[1] == 'fit2':          # function for the second level at z2 = e(1 sigma_g) + e(3d sigma_g) + 1/R - .004
    import h2_fit as F
    n, name = int(sys.argv[2]), sys.argv[3]; R = n/64; import numpy as np
    from h2p_grid_A import fsolve
    from h2_levels_A import fl
    e1 = -2*float(fsolve([R])[0][0])/R**2; lo, hi = .02, .6
    for _ in range(50):                                                     # level (0,1): M_0 + N_1 = 0
        q = (lo+hi)/2; M, Nn = fl(R, q); lo, hi = (q, hi) if M[0]+Nn(0, 0)[1] > 0 else (lo, q)
    z2 = round(e1-2*lo/R**2+1/R-.004, 4)
    b = min((F.fit_at(R, a, 4, 1, 300000, z2)[2], a) for a in [round(v, 3) for v in (.35*R+.2, .45*R+.25, .6*R+.3)]); T, c, v = F.fit_at(R, b[1], 4, 1, 900000, z2)
    json.dump({'R': R, 'al': round(b[1], 3), 'terms': T, 'c': [float('%.9g' % (ci*(R/2)**t[4])) for ci, t in zip(c, T)], 'z2': z2, 'est': [1, 1, 1, 1, 1]}, open(name, 'w'))
    print('second level R=%.6f z2 %.4f al %.3f sampling value %.4f (must be < 0)' % (R, z2, b[1], v), flush=True)
elif sys.argv[1] == 'cert2':
    import h2_engine_A as G, h2_levels_A as LV
    n, name, out = int(sys.argv[2]), sys.argv[3], sys.argv[4]; R = n/64; t = time.time(); P, al, Rq, d = G.load(name); assert float(d['R']) == R
    k = Rq/2; Sx, T, B0, B1, B2 = G.quantities(P, al, k); K = G.arb(k); K2 = K*K; z = G.arb(d['z2']); val = (B0-2*K2*z*B1+K2*K2*z*z*B2)-K*(T-K2*z*Sx); lv = LV.certify2(R, d['z2'])[0]; ok = bool(val < 0) and lv
    with open(out, 'a') as f: f.write(json.dumps({'n': n, 'R': R, 'z2': d['z2'], 'form': str((val/(K*K2*Sx)).str(6)), 'ok': ok})+'\n')
    print('RESULT second level R=%d/64 E2 >= %.4f form/norm %s levels %s %s time %.0fs mem %.0f' % (n, d['z2'], (val/(K*K2*Sx)).str(6), lv, 'OK' if ok else 'FAIL', time.time()-t, G.mem()), flush=True)
else:
    import h2_engine_A as G, h2_levels_A as LV
    n, name, out = int(sys.argv[2]), sys.argv[3], sys.argv[4]; R = n/64; t = time.time()
    P, al, Rq, d = G.load(name); assert float(d['R']) == R
    up, lo, q = G.bounds(P, al, Rq); lv = LV.certify(R, lo)[0] if lo is not None else False; u = float(up.upper())+1e-15
    with open(out, 'a') as f: f.write(json.dumps({'n': n, 'R': R, 'al': d['al'], 'K': len(d['c']), 'U': u, 'L': lo, 'levels': bool(lv)})+'\n')
    print('RESULT R=%d/64=%.6f al %.3f K %d  %.9f <= E <= %.9f width %.2e levels %s time %.0fs mem %.0f' % (n, R, d['al'], len(d['c']), lo if lo is not None else -9, u, u-(lo or 0), lv, time.time()-t, G.mem()), flush=True)
