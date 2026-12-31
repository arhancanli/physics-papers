#!/usr/bin/env python3
"""Pairs (lambda, eta) of pure noble gases.  r = lambda/((15/4)(R/M) eta); the theorem says r >= 1, Pr = (2/3)/r.
Sources (read 1 January 2027):  [BMV] Bich, Millat, Vogel, J. Phys. Chem. Ref. Data 19, 1289 (1990): recommended tables, and in Table 2 the deviation
of single transient hot-wire values at zero density (accuracy 0.5 per cent);  [BM] Berg, Moldover, J. Phys. Chem. Ref. Data 41, 043104 (2012): viscosity
at 25 C and zero density. Ne, Ar, Kr, Xe: MEASURED ratios to helium times the COMPUTED viscosity of helium. He: COMPUTED. Errors: one standard deviation;
[KL] oscillating disk 1959, as listed in [BM], Table 2 (helium measured);  [RPLN] Roder and others, J. Res. NIST 105, 221 (2000), Table 6: conductivity
extrapolated to zero density, transient and steady state averaged, +-0.10 is the expanded uncertainty (k = 2).
The recommended tables are used for two things only: to undo the deviation in lambda, and to carry eta from 25 C to the temperature of lambda. Second way for
that step: the exponent b of [BM], eta ~ T^b near 25 C.  argument: figure file"""
import sys, numpy as np
R = 8.314462618; T = np.array([290, 298.15, 300, 320, 340])
G = {  # M, eta table, lambda table [BMV]; eta(25 C), its error and b [BM]; eta [KL]; deviations in per cent: 300.65 K, 308.15 K
 'He': (4.002602, [19.47, 19.84, 19.92, 20.82, 21.70], [152.1, 155.0, 155.7, 162.7, 169.6], 19.8253, .0002, .69, 19.8482, -.03, -.1),
 'Ne': (20.1797, [31.20, 31.79, 31.93, 33.34, 34.73], [48.38, 49.30, 49.50, 51.71, 53.86], 31.7088, .0100, .68, 31.7494, -.3, 0.),
 'Ar': (39.948, [22.07, 22.59, 22.71, 23.96, 25.18], [17.24, 17.65, 17.74, 18.72, 19.68], 22.5666, .0060, .85, 22.6240, -.2, .2),
 'Kr': (83.798, [24.75, 25.39, 25.53, 27.07, 28.58], [9.212, 9.449, 9.502, 10.07, 10.64], 25.3062, .0080, .92, 25.3196, -.3, -.2),
 'Xe': (131.293, [22.48, 23.09, 23.23, 24.71, 26.17], [5.339, 5.483, 5.516, 5.867, 6.216], 23.0183, .0072, .98, 23.0580, -.3, -.1)}
def at(tab, t): return float(np.exp(np.polyval(np.polyfit(np.log(T/300), np.log(tab), 2), np.log(t/300))))
pts, bad, step = [], 0, 0
print('lambda and eta with the error of the source; r with both errors together; columns at the end: r with eta of 1959 (disk), step of eta by the table and by the exponent of [BM]')
for g, (M, e, l, e25, u, b, disk, d1, d2) in G.items():
    for t, dv, who in ((300.65, d1, 'Kestin 1980'), (308.15, d2, 'Assael 1981')):
        lam = at(l, t)*(1+dv/100); s = at(e, t)/at(e, 298.15); eta = e25*s; r = lam/(3.75*R/M*eta); er = r*np.hypot(.005, u/e25); s2 = (t/298.15)**b; step = max(step, abs(s2/s-1))
        pts.append((g, t, r, er)); f = r+er < 1; bad += f
        print('%s %s %.2f K %s lambda %.3f(%.3f) eta %.4f(%.4f)%s r = %.4f(%.0f) Pr = %.4f | %.4f %.5f %.5f' % ('BELOW' if f else 'ok ', g, t, who, lam, .005*lam, eta, u*s, ' COMPUTED' if g == 'He' else '', r, 1e4*er, 2/3/r, r*e25/disk, s, s2))
print('the two ways to carry eta to 300.65 and 308.15 K differ by at most %.2f per cent' % (100*step))
M, e, l, e25, u, b, disk = G['Ar'][:7]; hot = []
for t, lam in ((300, 17.61), (320, 18.53), (340, 19.43)):
    s = at(e, t)/at(e, 298.15); eta = e25*s; r = lam/(3.75*R/M*eta); v = .003 if t > 300 else .0006; er = r*np.hypot(.10/lam, v); hot.append((t, r, er))
    print('%s Ar %.0f K Roder 2000 lambda %.2f(.10) (k = 2) eta %.3f(%.3f) r = %.4f(%.0f), 1-r = %.2f errors; floor for lambda %.2f; with 1 per cent for lambda: error %.0f; eta by the exponent: r = %.4f; disk 1959: %.4f; table [BMV] is %.2f per cent higher'
          % ('BELOW' if r+er < 1 else 'ok ', t, lam, eta, v*eta, r, 1e4*er, (1-r)/er, 3.75*R/M*eta, 1e4*r*np.hypot(.01, v), lam/(3.75*R/M*e25*(t/298.15)**b), r*e25/disk, 100*(at(l, t)/lam-1)))
good = bad == 0 and step < .001 and [r+er < 1 for _, r, er in hot] == [False, True, True]
print('eight measured pairs (Ne, Ar, Kr, Xe) and two of helium (eta computed) are compatible with r >= 1; argon 2000: 300 K compatible, 320 and 340 K below the floor by more than the stated error'); print('RESULT ALL PASSED' if good else 'RESULT FAILED')
if len(sys.argv) > 1:
    import matplotlib; matplotlib.use('pdf'); import matplotlib.pyplot as plt
    plt.rcParams.update({'font.size': 8.5, 'font.family': 'serif', 'mathtext.fontset': 'cm'})
    m = np.arange(-2, 3.01, .5); P = [.64231, .65305, .66064, .66516, 2/3, .66517, .66070, .65329, .64305, .63017, .61496]  # prandtl_check.py, last line but two
    fg, (a, b) = plt.subplots(1, 2, figsize=(6.4, 3.0), width_ratios=(1, 1.3)); red = '#b5443c'; bl = '#23527c'; gr = '#777777'
    for x in (a, b): x.axhspan(2/3, 1, color=red, alpha=.10, lw=0); x.axhline(2/3, color=red, lw=1.2); x.spines[['top', 'right']].set_visible(False)
    xs = np.linspace(-2, 3, 200); a.plot(xs, np.polyval(np.polyfit(m, P, 8), xs), color=bl, lw=1.4)
    a.plot([0], [2/3], 'o', color=red, ms=5); a.plot([1], [.66070], 's', color=bl, ms=5); a.set_ylim(.61, .69); a.set_xlabel('exponent $m$ in $g\\,\\sigma\\propto g^m$'); a.set_ylabel('Pr')
    a.text(.5, .6785, 'excluded (one species)', color=red, ha='center'); a.annotate('Maxwell', (0, 2/3), (-1.3, .6705), color=red, fontsize=8); a.annotate('hard spheres', (1, .6607), (-.95, .650), color=bl, fontsize=8)
    for i, (g, t, r, er) in enumerate(pts):
        c = gr if g == 'He' else bl
        b.errorbar(i//2+(-.15 if t < 305 else .15), 2/3/r, 2/3/r*er/r, fmt='o' if t < 305 else 's', color=c, ms=4, lw=1, mfc=c if t < 305 else 'white')
    for i, (t, r, er) in enumerate(hot): b.errorbar(5.3+i*.8, 2/3/r, 2/3/r*er/r, fmt='^', color=red, ms=4, lw=1)
    b.axvline(4.65, color='#bbbbbb', lw=.8, ls=':'); b.set_xlim(-.6, 7.4); b.set_ylim(.655, .686)
    b.set_xticks([0, 1, 2, 3, 4, 5.3, 6.1, 6.9], ['He', 'Ne', 'Ar', 'Kr', 'Xe', '300', '320', '340'], fontsize=8); b.set_xlabel('hot wire 1980, 1981              Ar, $T$/K (2000)', fontsize=8)
    b.text(2., .6825, 'excluded (one species)', color=red, ha='center'); b.set_ylabel('Pr')
    fg.tight_layout(); fg.savefig(sys.argv[1], metadata={'CreationDate': None})
sys.exit(not good)
