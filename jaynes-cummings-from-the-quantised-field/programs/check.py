"""Compares the logs with the numbers printed in the paper. usage: check.py LOGDIR [all|alltimes|shift|ladder|revival]"""
import glob, os, sys
D = sys.argv[1]; group = sys.argv[2] if len(sys.argv) > 2 else 'all'; v = {}; bad = 0
for f in glob.glob(os.path.join(D, '*.log')):
    t = open(f).read()
    if 'RESULT done' not in t: print('incomplete:', os.path.basename(f)); bad += 1
    for l in t.splitlines():
        if l.startswith('VALUE'): p = l.split(); v[p[1]] = float(p[2])
def near(n, x, tol):
    global bad
    if n not in v or abs(v[n] - x) > tol: print('not as in the paper:', n, v.get(n), 'expected', x); bad += 1
def less(n, x):
    global bad
    if n not in v or not v[n] < x: print('not below', x, ':', n, v.get(n)); bad += 1
if group in ('all', 'alltimes'):                                  # error of the probability divided by g^2, times up to 1e7/g
    for g in ('0.08', '0.04', '0.02', '0.01'): less('atom_exact_splitting_g' + g, 1.9)
if group in ('all', 'shift'):                                     # place of the resonance, amplitude with the shift
    for g in ('0.04', '0.02', '0.01'): near('atom_balance_found_g' + g, v.get('atom_balance_formula_g' + g, 9), 2e-3)
    for g in ('0.040', '0.020', '0.010', '0.005'): less('second_formula_D0.8_g' + g, 4.6)
if group in ('all', 'ladder'):                                    # error divided by g sqrt n + g^2 n t
    for g in ('0.0100', '0.0050', '0.0025'): less('atom_fock_ratio_g' + g, 1.2)
if group in ('all', 'revival'): near('revival_toy_max', .279, 6e-4); near('revival_formula_max', .279, 3e-2)
if group == 'all':
    for g in ('0.08', '0.04', '0.02', '0.01'): near('atom_gv_formula_late_g' + g, 1, 2e-3); near('atom_splitting_error_over_g3_g' + g, -.1776, 3e-4); near('atom_late_time_times_g3_g' + g, 17.7, .05)
    near('atom_v', .38995, 1e-5); near('atom_E2_over_w0', 2.24, 5e-3); near('oscillator_E2_over_w0', 2, 1e-6); near('atom_balance_formula_g0.01', -.2987, 1e-4)
    for g in ('0.0100', '0.0050', '0.0025'): near('oscillator_fock_error_few_periods_g' + g, .989, 1e-3)
    near('atom_fock_error_few_periods_g0.0025', .054, 6e-4)
    for d in ('0.0', '0.8'):
        for g in ('0.040', '0.020', '0.010', '0.005'): less('second_formula_D%s_g%s' % (d, g), 4.6); less('second_dark_D%s_g%s' % (d, g), 3.4); near('second_splitting_formula_D%s_g%s' % (d, g), -.98, .06)
    near('second_no_shift_D0.8_g0.040', 8.5, .1); near('second_no_shift_D0.8_g0.005', 52.4, .1)
    for f in (3, 10, 30):
        for g in ('0.004', '0.002'): less('second_detuned_%d_g%s' % (f, g), 2.0)
    near('height', .27537, 1e-5); near('side_nm', 85.9, .05); near('hydrogen_v', .0397, 1e-4); near('splitting_GHz', 651, .6); near('ratio_to_width', 6521, 1); near('second_mode_over_w0', 1.58, 5e-3); near('delta_hydrogen', .0347, 1e-4)
    for m, a in ((4, .286), (25, .279), (100, .276), (400, .276), (1600, .275)): near('window_max_%d' % m, a, 6e-4); less('poisson_error_%d' % m, .44); less('poisson_error_x1_%d' % m, .78); less('envelope_excess_%d' % m, .11)
    for m in (25, 100, 400, 1600): less('quiet_%d' % m, v.get('quiet_bound_%d' % m, 0)); less('continuous_max_%d' % m, 1e-12); less('place_times_sqrtm_%d' % m, 3.6)
    near('revival_toy_minus_jc', .0006, 6e-5); near('revival_toy_minus_formula', .076, 6e-4); near('revival_continuous_minus_toy', .279, 6e-4)
print('%d values read, group %s, %d not as expected' % (len(v), group, bad)); sys.exit(1 if bad else 0)
