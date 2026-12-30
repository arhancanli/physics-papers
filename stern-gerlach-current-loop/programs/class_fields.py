# Theorem C and Section 6 of the paper: CLASSES of fields given by assumed bounds (no magnet is computed), clock started behind the last slit.
# The chain of estimates is the function "estimates" of loop1.py; only the bounds of the field differ.  usage: python3 -I -B class_fields.py
import math, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from guard import guard, rss
if __name__ == '__main__': guard()
import numpy as np, loop1
from loop1 import ATOM, estimates, structure, spin, flux, kB, mue, up_, dn_
# The convex set K of these classes is a PRODUCT (interval of y) x (convex set across): only then |d_y(n o F)| <= 1/ly, the number Ry below (Section 4.3 of the paper).
def zone(at, L, b0, b1, lp, ly, Gp, Gy, G2, n=400):
    """one zone: length L (mm), b0 <= |B| <= b1 (T), logarithmic lengths lp (across), ly (along the flight) in mm, |d_aB| <= Gp across, Gy along (T/m), |D^2B| <= G2 (T/m^2), on the balls.  Cells in |B|."""
    e = np.geomspace(b0, b1, n+1); lo, hi = e[:-1]*(1-1e-12), e[1:]*(1+1e-12); li = 1/np.array([lp, ly, lp]); g = np.array([Gp, Gy, Gp])*1e-3; ll = np.outer(li, li); o = np.ones(n); w = 1+1e-12
    r1 = np.minimum(li[:, None]*o, g[:, None]/lo)*w; s1 = np.minimum(li[:, None]*hi, g[:, None]*o)*w; rr = r1[:, None]*r1[None]; rs = r1[:, None]*s1[None]
    d = dict(b0=lo, b1=hi, r1=r1, s1=s1, r2=np.minimum(2*ll[:, :, None]*o, (G2*1e-6+rs+rs.transpose(1, 0, 2))/lo)*w, s2=np.minimum(2*ll[:, :, None]*hi, G2*1e-6+hi*rr)*w, r3=14*np.einsum('a,b,c->abc', li, li, li)[..., None]*o*w, s3=6*np.einsum('a,b,c->abc', li, li, li)[..., None]*hi*w)
    X = Gp**2+Gy**2; Y = 1/(lp*1e-3)**2+1/(ly*1e-3)**2;                 # operator norms: the bounds across hold for EVERY unit vector orthogonal to y
    mu = mue+abs(at['mun'])+2*at['d']*hi; hs = float((mu*(G2+np.minimum(X/lo, math.sqrt(X*Y)))+2*at['d']*X).max())*(1+1e-9)
    return dict(L=L, S=structure(d, spin(at, lo, hi)), hs=hs, R=math.sqrt(Y+1/(lp*1e-3)**2), Ry=1e3/ly, R2=2*(Y+1/(lp*1e-3)**2))
def loss(name, zs, v1, v2, pw, rho, GL):
    """(4.14) of the paper with eps_1 = 0: probability to be outside the ball of the own path, for each level separately"""
    at = ATOM[name]; m = 60; sl = [(z['L']*1e-3/v1/m, z['S'], z['hs']) for z in zs for _ in range(m)]
    o = estimates(at, GL, sl, max(z['R'] for z in zs), max(z['Ry'] for z in zs), max(z['R2'] for z in zs), pw, rho, v2, 0.0, name == 'H', single=True); o['loss'] = (math.sqrt(o['D2'])+o['e2']+o['dII'])**2*(1+1e-6); return o
def table(txt, name, zs, GL, T, speeds, pws, rho, every=4):
    M = ATOM[name]['M']; tot = good = 0.0; print(txt)
    for n, (v1, v2) in enumerate(zip(speeds[:-1], speeds[1:])):
        w = flux(v2, T, M)-flux(v1, T, M)-1e-12; o, pw = min(((loss(name, zs, v1, v2, p, rho, GL), p) for p in pws), key=lambda q: q[0]['loss']); tot += w; good += w*max(0, 1-o['loss'])
        if n % every == 0: print('   %5.0f..%-5.0f m/s, width %.2f um, ball %.0f um: loss <= %.4f (2D %.4f, eps2 %.1e, atom %.4f), share of the beam %.4f' % (v1, v2, pw*1e6, rho*1e6, up_(o['loss']), up_(o['D2']), o['e2'], up_(o['dII']), w))
    print('   RESULT beam of %g K, %.0f..%.0f m/s = %.4f of the beam: near the end point of the own path >= %.4f of ALL atoms of these levels, >= %.4f of those with these speeds' % (T, speeds[0], speeds[-1], tot, dn_(good*(1-1e-6)), dn_(good/tot*(1-1e-6))))
def entrance(at, Lp, Gmax, G2, b0, Le, ly):
    """from the slit: |B| from b0 to 3 T within Le mm with |d_yB| <= |B|/ly; then the poles, .8 to 3 T.  lp is chosen so that |d_aB| <= |B|/lp follows from |d_aB| <= Gmax at .8 T"""
    assert Le >= ly*math.log(3/b0); lp = round(.8/Gmax*1e3*.98, 4); print('   ell across %.3f mm' % lp); return [zone(at, Le, b0, 3.0, lp, ly, Gmax, 1600.0, G2), zone(at, Lp, .8, 3.0, lp, 30.0, Gmax, 50.0, G2)]
if __name__ == '__main__':
    geo = lambda a, b, n: [a*(b/a)**(i/n) for i in range(n+1)]; HS1 = math.sqrt(3)*3000
    G = dict(b=3.0, op1=3000.0, hs1=HS1, hs2=1e7, hs3=1e11)                                        # whole space: |B| <= 3 T, |d_aB| <= 3000 T/m, |D^2B| <= 1e7 T/m^2, |D^3B| <= 1e11 T/m^3 (Hilbert-Schmidt norms)
    at = ATOM['H']; zs = entrance(at, 30.0, 1700.0, 3e6, .3, 2.4, 1.0)
    table('HYDROGEN, levels 1 and 2 (pushed towards weaker field), clock at .3 T, 2.4 mm + 30 mm, gradient <= 1700 T/m, |D^2B| <= 3e6 T/m^2, 4373 m/s +- 2 per cent', 'H', zs, G, 663.0, [4286.0, 4460.0], (.4e-6, .5e-6, .6e-6), 80e-6)
    table('the same, thermal beam', 'H', zs, G, 663.0, geo(2600.0, 9000.0, 28), (.45e-6, .6e-6), 80e-6)
    T = .03/4460.0, .03/4286.0; mm = mue-at['mun']; lo_, hi_ = mm*1000*T[0]**2/2/at['M']*1e3, (mue+at['mun'])*1406*T[1]**2/2/at['M']*1e3; ent = (mue+at['mun'])*1406/at['M']*(.0024/4286)*(.0324/4286)*1e3
    print('   displacement at the plate if the gradient of |B| on the path lies between 1000 and 1406 T/m: between %.3f and %.3f mm from the part between the poles, changed by at most %.3f mm in the entrance' % (dn_(lo_*.993, 3), up_(hi_, 3), up_(ent, 3)))
    at = ATOM['107Ag']
    for Gm, G2 in ((1800.0, 3e6), (2500.0, 5e6)):
        zs = entrance(at, 35.0, Gm, G2, .02, 5.1, 1.0); table('107Ag as a point body, clock at 20 mT, 5.1 mm + 35 mm, gradient <= %.0f T/m, |D^2B| <= %.0e T/m^2, 550 m/s +- 2 per cent' % (Gm, G2), '107Ag', zs, G, 1300.0, [539.0, 561.0], (.1e-6, .12e-6, .14e-6), 70e-6)
        table('the same, thermal beam', '107Ag', zs, G, 1300.0, geo(300.0, 1100.0, 26), (.11e-6, .14e-6), 70e-6)
    W = dict(b=1.0, op1=11.0, hs1=11*math.sqrt(3), hs2=3000.0, hs3=0.0)                              # whole space for the weak field: |B| <= 1 T, |d_aB| <= 11 T/m, |D^2B| <= 3000 T/m^2
    for nm in ('107Ag', '109Ag'):
        at = ATOM[nm]; zs = [zone(at, 450.0, .002, .008, .18, 200.0, 11.0, .04, 3000.0)]
        table('WEAK FIELD, %s, 550 m/s +- 1 per cent, 450 mm, 2 to 8 mT, |d_aB| <= 11 T/m, |D^2B| <= 3000 T/m^2' % nm, nm, zs, W, 1300.0, [545.0, 555.0], (.4e-6, .45e-6, .5e-6), 62e-6)
        s = spin(at, np.array([.002]), np.array([.008])); P = mue+at['mun']; inner = 2*P*P*.008/math.sqrt(at['A']**2+4*P*P*.008**2)*(1+1e-9)+2*at['d']*.008; T = .45/555*(1-1e-12), .45/545*(1+1e-12); o1 = (mue-abs(at['mun'])-2*at['d']*.008)*9*T[0]**2/2/at['M']*1e6; i1 = inner*11*T[1]**2/2/at['M']*1e6
        print('   gradient of |B| on the paths between 9 and 11 T/m along z: outer paths displaced by >= %.1f um, inner ones by <= %.1f um, distance >= %.1f um; moment of the inner levels <= %.4f mu_B' % (dn_(o1, 1), up_(i1, 1), dn_(o1-i1, 1), up_(inner/9.2740101e-24)))
    print('RSS %.0f MB' % rss(200))
