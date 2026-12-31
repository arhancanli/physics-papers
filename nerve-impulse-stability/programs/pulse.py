"""Existence of the pulse at 18.5 C and the transfer matrices along it (ball arithmetic, python-flint). usage: pulse.py OUTFOLDER MODE
interval : the whole interval of speeds K0 -/+ 7.8e-121 reaches the block |a|,|y| <= al at rest; writes OUTFOLDER/transfer.npz (about 94 MB). Some 8 minutes.
sides    : its two ends arrive there with |a| > |y| and with opposite signs of a: EXISTENCE CERTIFIED. Needs transfer.npz. Some 7 minutes.
wrong    : control: speeds K0 (1 -/+ 1/1000) must leave, V above 100 mV or below -30 mV (1 to 2 minutes).
shifted  : control: the interval moved by 5e-120 must be refused (some 15 minutes)."""
import sys, os, time, resource; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from hhcert import *
out, mode = sys.argv[1], sys.argv[2]; TEMP, Z1, AMP, al, DK = '37/2', 24., 14, .006, '7.8e-121'
KS = '10.4380510601011236922764862383185791218586697719783262369458431317579766893757074517491511324747585761291802998473195099766735716333'      # found by shooting in floating point; how it was found plays no role
t = time.time(); ctx.dps = 200; K0 = arb(KS).mid(); dK = arb(DK).mid()
def pr(*a): print(*a, round(time.time()-t, 1), 's', flush=True)
def peak(): print('peakMB', resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform == 'darwin' else 1e3))
if mode == 'wrong':
    left = 0
    for sg in (1, -1):
        ctx.dps = 200; K = (K0*(1+sg*arb(1)/1000)).mid(); p = run(K, TEMP, Z1, AMP, False, lambda *a: None, stop=lambda z, x: float(x[0]) > 100 or float(x[0]) < -30)
        V = float(p['peak']); out_ = p['z'] < Z1-1e-9; left += out_; pr('K0*(1%+.0e): stopped at z = %.3f ms, largest V %.2f, error %.1e, steps %d' % (sg*1e-3, p['z'], V, p['err'], p['nstep']), 'LEAVES' if out_ else 'STAYS')
    print('CONTROL wrong speeds: '+('refused' if left == 2 else 'ACCEPTED')); peak(); sys.exit(0 if left == 2 else 1)
if mode == 'shifted': K0 = (K0+arb('5e-120')).mid()
KB = K0+ball(up(dK)); ctx.dps = 60; o = rest_data(HH(KB, TEMP)); H, kap, mu0 = float(up(o['H'])), float(o['kap'].lower()), float(o['lam'][0]); eta = H*2**.5*al*1.0001
pr('rest', [x.str(10, radius=False) for x in o['R']], 'exponents', [x.str(10, radius=False) for x in o['lam']]); pr('H', H, 'kappa', kap, 'block al', al, 'eta', eta); assert 2*eta < kap and 4*eta < mu0
def norm_y(p): return up(sum((up(p['y'][i, 0])**2 for i in range(1, 5)), arb(0)).sqrt())
if mode == 'interval':
    ctx.dps = 200; p = run(KB, TEMP, Z1, AMP, True, pr); y2 = norm_y(p); a = p['y'][0, 0]; assert bool(up(a) < arb(al)) and bool(y2 < arb(al)); st = p['st']
    pr('INTERVAL IN THE BLOCK: a =', a.str(5), '|y| <=', float(y2), 'largest V at a grid point', p['peak'], 'da/dK %.4e' % float(sum(float(p['Si'][0, j])*p['dXdK'][j] for j in range(5))), 'steps', p['nstep'], 'stored', len(st))
    np.savez(out+'/transfer.npz', z=[x[0] for x in st], h=[x[1] for x in st], rho=[x[2] for x in st], aU=[x[3] for x in st], mid=np.array([x[4] for x in st]), rad=np.array([x[5] for x in st]), dist=[x[6] for x in st],
        cells=np.array(p['cells']), Kstr=K0.str(150, radius=False), dK=float(up(dK))*1.0000001, temp=TEMP, y1=float(y2)*1.0000001, a1=float(up(a))*1.0000001, Z1=Z1, peak=p['peak']); peak(); sys.exit(0)
if mode == 'sides':
    d = np.load(out+'/transfer.npz'); pr('interval run: |a| <=', float(d['a1']), '|y| <=', float(d['y1']), 'dK', float(d['dK'])); ctx.dps = 160
    assert float(d['Z1']) == Z1 and float(d['dK']) >= float(dK) and max(float(d['a1']), float(d['y1'])) < al and bool(up(arb(str(d['Kstr']))-K0) < arb(10)**(-135))
side = []; inside = True
for sg in (-1, 1):
    ctx.dps = 200; p = run((K0+sg*dK).mid(), TEMP, Z1, AMP, False, lambda *a: None); y2 = norm_y(p); a = p['y'][0, 0]; ok = bool(up(a) < arb(al)) and bool(y2 < arb(al)) and bool(a.abs_lower() > y2); inside &= ok
    side.append(1 if bool(a > 0) else -1 if bool(a < 0) else 0); pr('end %+d: a =' % sg, a.str(5), '|y| <=', float(y2), 'in the block with |a| > |y|:', ok)
ok = inside and side[0]*side[1] == -1; ctx.dps = 120
if mode == 'shifted': print('CONTROL shifted interval: '+('ACCEPTED' if ok else 'refused')); peak(); sys.exit(1 if ok else 0)
assert ok; print('EXISTENCE CERTIFIED: K in', KB.str(100), '; speed in m/s for a = 238 um, R2 = 35.4 ohm cm:', ((KB*q('238/10000')/(2*q('354/10000'))).sqrt()*10).str(100)); peak()
