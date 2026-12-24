# Decides whether a finished piece has passed.  usage: python3 judge.py NAME LOGFILE EXITSTATUS ; exit status 0 = passed.
# A program must end with status 0, print RESULT, contain no error word, and the numbers in its log must satisfy the conditions below.
import re, sys
name, log, code = sys.argv[1], open(sys.argv[2]).read(), int(sys.argv[3])
F = r'([-+]?\d+\.?\d*(?:e[-+]?\d+)?)'
def num(pat): return [float(x) for x in re.findall(pat, log)]
def every(v, f, n=1): return len(v) >= n and all(map(f, v))
def near(v, w, eps): return len(v) >= len(w) and all(abs(a-b) <= eps for a, b in zip(v, w))
if re.match(r'control_cert[12]_', name):
    # controls of the two certificates for block (IV): refused for the expected reason and for no other
    why = {'cert1_u': 'no gap', 'cert1_contact': 'Delta < 1 not proved', 'cert1_noise': 'J_0 > 0 not proved',
           'cert2_u': 'a level lies below E0 + gap_target (Cholesky)', 'cert2_contact': 'Delta < 1 not proved', 'cert2_double': 'a number is not finite'}[name[8:]]
    ok = code == 1 and log.rstrip().endswith('RESULT program %s FAIL: %s' % (name[12], why)) and ' OK ' not in log and 'Traceback' not in log and 'STOP' not in log
    print('control refused' if ok else 'CONTROL NOT REFUSED'); sys.exit(0 if ok else 1)
if re.match(r'control_(block2|sum)_', name):
    # controls of the two programs for Theorem 2.6: refused for the expected reason and for no other
    why = {'block2_hopping': r'REFUSED: the table says eo\[0\] = 0\.36911, computed 0\.357142', 'block2_contact': r'REFUSED: the table says J0lo\[0\] = 32\.795, computed 14\.88',
           'block2_table': r'REFUSED: the table says al\[0\] = 0\.0177, computed 0\.017722', 'sum_claim': r'at L = 1e5: 0\.0003567 .*\nREFUSED: a = 0\.0004 is',
           'sum_hopping': r'at L = 1e5: -0\.0000\d+ .*\nREFUSED: a = 0 is', 'sum_feedback': r'at L = 1e5: -0\.00\d+ .*\nREFUSED: a = 0 is'}[name[8:]]
    ok = code == 1 and re.search(why, log) and log.rstrip().endswith('RESULT refused') and ' OK' not in log and ' proved' not in log and 'Traceback' not in log and 'STOP' not in log
    print('control refused' if ok else 'CONTROL NOT REFUSED'); sys.exit(0 if ok else 1)
if name.startswith('control_'):
    ok = code != 0 and len(re.findall(r'^REFUSED', log, re.M)) == 1 and 'RESULT refused' in log and 'Traceback' not in log
    print('control refused' if ok else 'CONTROL NOT REFUSED'); sys.exit(0 if ok else 1)
def flux_table():
    r = [[float(x) for x in re.findall(F, q)] for q in re.findall(r'(?:crystal pi flux|all signs \+ +) \[(.*?)\]', log)]
    return len(r) == 6 and all(min(x) > -1e-6 for x in r[::2]) and all(x[4] < -1e-3 for x in r[1::2])
cond = {
 'certificate': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 5 and 'REFUSED' not in log,
 'constants': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 13 and 'REFUSED' not in log,
 'cert1': lambda: re.search(r'^RESULT program 1 OK', log, re.M) and num(r'OK gap >= ' + F)[0] >= .05425 and near(num(r'J_0 = ' + F + r' \+-'), [.044708], 1e-6) and num(r'J_0 = \S+ \+- ' + F)[0] < 2e-5 and num(r'Delta in \[' + F)[0] > .3197 and num(r'Delta <= ' + F)[0] < .3209,
 'cert2': lambda: re.search(r'^RESULT program 2 OK', log, re.M) and num(r'OK gap >= ' + F)[0] >= .0542 and num(r'J_0 in \[' + F)[0] > .0447083 and num(r'J_0 in \[\S+, ' + F)[0] < .0447085 and num(r'Delta in \[' + F)[0] > .32029 and num(r'Delta <= ' + F)[0] < .32031,
 'one_blocks': lambda: near(num(r'main example: \[' + F), [17.6318], 1e-3) and '9.77150e-01' in log and near(num(r'contact \(2,1,1\), U/t= 60.0: J0\*U= +' + F), [28.5428], 1e-3),
 'one_domination': lambda: every(num(r'largest value/bound of (?:\(4\.3\)|one reflection) = ' + F), lambda x: 0 < x <= 1.000001, 2) and every(num(r'imaginary part ' + F), lambda x: x < 1e-10) and max(num(r'value/bound \[' + F)) <= 1.00001 and every(num(r'wrong crystal sign, electron flux pi: ' + F), lambda x: x > 1.5),
 'one_two_blocks': lambda: every([abs(a-b) for a, b in zip(num(r'J_0 from levels ' + F), num(r'J_0 from levels \S+ \(formula ' + F))], lambda x: x < 1e-3, 4) and every([abs(a-b) for a, b in zip(num(r'Delta ' + F), num(r'Delta \S+ \(formula ' + F))], lambda x: x < .02, 4),
 'one_feedback': lambda: every(num(r'rounds 96: .*?difference ' + F), lambda x: abs(x) < 2e-6, 2) and every(num(r'control, time reversed: difference ' + F), lambda x: abs(x) > 5e-6, 2) and every(num(r'-> ' + F), lambda x: x < 1e-12, 4),
 'one_regain': lambda: every(num(r'(?:- U\| =|- Q/2\| =) ' + F), lambda x: x < 1e-10, 2) and num(r'w\^-1 T\*P w\^-1 = ' + F)[0] <= num(r'c0/\(2r\)\) = ' + F)[0] and num(r'phi Q_1 = ' + F)[0] <= num(r'<= bound ' + F)[0],
 'one_magnet': lambda: every(num(r'np\.float64\(' + F) or num(r'[\[ ](0\.\d+)[,\]]'), lambda x: x > 0, 28),
 'one_model_b_ring': lambda: every(num(r'violations (\d+)(?:;|, largest)'), lambda x: x == 0, 2) and every(num(r'without the reference sign: violations (\d+)'), lambda x: x > 0),
 'one_model_b_flux': flux_table,
 'two_chain': lambda: every(num(r'ident=' + F), lambda x: abs(x) < 1e-6, 10) and every(num(r'slack=' + F), lambda x: x > 0, 10),
 'two_operator': lambda: every(num(r'(?:random|twist pi|flat): ' + F), lambda x: x > -1e-6, 9) and every(num(r'WRONG phase: ' + F), lambda x: x < -.1, 3),
 'two_model_b': lambda: every(num(r'GD min\(lhs-E0\)=' + F), lambda x: x > -1e-8, 7) and every(num(r'ratio to bound ' + F), lambda x: x <= 1, 7) and any(x < 0 for x in num(r'all signs \+: ' + F)),
 'two_model_b_control': lambda: every(num(r"'right': " + F), lambda x: x > -1e-8, 2) and min(num(r"'wrong phase': " + F)) < -1 and min(num(r"'price x 0\.5': " + F)) < -1,
 'two_lattice': lambda: every(num(r'\(4\.3\) err ' + F), lambda x: x < 1e-10, 12) and every(num(r'\(4\.4\) ratio ' + F), lambda x: x <= 1, 12) and every(num(r'\|m\| ratio ' + F), lambda x: x <= 1.0001, 12),
 'two_block': lambda: near(num(r'U/t=20: .*?Dl=' + F), [.23188], 1e-4) and near(num(r'above ' + F), [11.78], .05),
 'three_block': lambda: every(num(r'1024 states=(\d+)'), lambda x: x == 2, 5) and every(num(r'\|numerics-\(formula\+const\)\| in units t\^2/U: ' + F), lambda x: x < .1),
 'three_dressing': lambda: near(num(r'lam/t=0\.020: .*?dressed rate/\(lam\^2J0/2\)=' + F), [1.23188, 1.13882], 1e-3) and every(num(r'bare rate/\(\.\.\)=' + F), lambda x: x > 2, 8),
 'three_scales': lambda: near(num(r'1/g\^2=' + F), [1345], 2),
 'four_blocks': lambda: '17.63179' in log and '0.977147' in log and near(num(r'J0\*\|U\|=' + F), [38.2688, 37.8495, 32.7955, 29.2988, 28.5428], 1e-3),
 'five_count': lambda: near(num(r'excludes lambda above 10\^' + F), [-1283.4, -2722.0, -5.83, -6.77, -5.98, -6.89, -6.21, -7.13, -4.80, -19.85], .1) and near(num(r'any a > 0: eta_l <= \S+ slot l >= ' + F), [296.5, 1.13, 1.36, 1.76, 1.01], .02) and every([abs(a-b) for a, b in zip(num(r'at l = 2: 10\^' + F), num(r'both times 10\^' + F))], lambda x: x < 1e-5, 3) and near(num(r'Y\(0\.11\) = ' + F), [.248372], 1e-5),
 'five_window': lambda: near(num(r'J_0 = ' + F), [.04470836], 1e-7) and near(num(r'alpha = ' + F), [.3202967], 1e-6) and near(num(r'N = 7: ' + F), [.054258], 1e-5) and [x > 0 for x in num(r'N = 0\.\.5, 7: ' + F)] == [False, True, True, False] and 'a pair only at u = [4.0]' in log and every(num(r'\(u = 0\): ' + F), lambda x: x < 1e-9) and every(num(r'without site energies.*?largest value ' + F), lambda x: x < -.01) and every(num(r'on one site: ' + F), lambda x: x < .25),
 'block2_constants': lambda: log.rstrip().endswith('RESULT block2_constants OK') and len(re.findall(r'^table entries confirmed: ', log, re.M)) == 2 and 'eo ge J0lo J0hi al kaplo kaphi z0' in log and 'alpha tau n0 cLE cO cR tauP y ne nee nE ns nsE Im d d2pp' in log and 'residuals below 1e-60' in log and 'rho has one sign' in log,
 'block2_sum_1': lambda: 'chain counts {1: 96, 2: 1956, 3: 48228} closed weight 1590 pair 167' in log and num(r'at L = 1e5: ' + F)[0] >= .00034 and num(r'additive constant <= ' + F)[0] < .5 and 'RESULT lambda = 0.0001 U : a >= 0.00034 proved' in log,
 'block2_sum_2': lambda: num(r'at L = 1e5: ' + F)[0] >= .00119 and num(r'additive constant <= ' + F)[0] < .5 and 'RESULT lambda = 0.00005 U : a >= 0.00119 proved' in log,
 'block2_sum_3': lambda: num(r'at L = 1e5: ' + F)[0] >= .00141 and num(r'additive constant <= ' + F)[0] < .5 and 'RESULT lambda = 0.00002 U : a >= 0.00141 proved' in log,
 'six_sum': lambda: near(num(r': a=' + F), [.000362, .001207, .001427, .001208, .000758, .000364, .0001, .000005], 1.5e-6) and num(r'lambda=1\.30e-04 .*?: a=' + F)[0] < 0,
 'six_constants': lambda: near(num(r'J_0 = ' + F), [32.795466], 1e-5) and near(num(r'alpha = ' + F), [.017722], 1e-5) and near(num(r' s = ' + F), [80.039], .01) and num(r'zeta_0 = ' + F)[0] > .71879 and 0 < num(r'd_0 = ' + F)[0] < 484.6 and every(num(r'at lambda = 1e-4: ' + F), lambda x: x > .003, 3),
 'six_identities': lambda: every(num(r'\|dV\+Th\|=' + F), lambda x: x < 1e-8, 6) and every(num(r'\|Th\*LV-Z/2\|=' + F), lambda x: x < 1e-12, 6) and every([b-a for a, b in zip(num(r'tr U\^-1 Z=' + F), num(r'<= sum W F=' + F))], lambda x: x > 0, 6) and every(num(r'Z<=La: ' + F), lambda x: x > -1e-10, 6) and every([abs(a-b) for a, b in zip(num(r'max over vertices=' + F), num(r'formula=' + F))], lambda x: x < 1e-6, 5) and every(num(r'bond generator: ' + F + r' ') + num(r'bond generator: \S+ ' + F), lambda x: x < 1e-12, 2),
 'six_rings': lambda: num(r'smallest slack in 60 random cases: ' + F)[0] > 0,
 'six_two_blocks': lambda: near(num(r'\|\|T\|\|=' + F), [12.], 1e-3) and near(num(r'\|\|y\|\|=' + F), [7.7907], 1e-3) and every([b-a for a, b in zip(num(r'\|E psi~\|=' + F), num(r'2 lam\^2 nE/ge=' + F))], lambda x: x > 0, 3) and every([b-a for a, b in zip(num(r'actual/lam\^2=' + F), num(r'\(pp2/6\)/lam\^2=' + F))], lambda x: x > 0, 2),
 'seven_constants': lambda: near(num(r"'J0': " + F), [32.795466], 1e-5) and near(num(r"'al': " + F), [.017722], 1e-6) and near(num(r"'ns': " + F), [80.0394], 1e-3) and near(num(r"'nsE': " + F), [74.777], 1e-3) and near(num(r"'n0': " + F), [3.903695], 1e-5) and 78 < num(r"'I': " + F)[0] < 79.181 and 470 < num(r"'delta': \['" + F)[0] < 484.6 and 'tau log-convex on the grid True' in log,
 'seven_sum': lambda: "chains {0: 6, 1: 96, 2: 1956, 3: 48228} closed 1590 pair 167" in log and every([x-y for x, y in zip(num(r'a at L=1e5: ' + F), [.00034, .00119, .00141, 9e-5]*2)], lambda x: x > 0, 8) and every(num(r'best a at lam=0\.000125: ' + F), lambda x: 0 < x < 1e-5, 2) and every(num(r'best a at lam=0\.00013: ' + F), lambda x: x < 0, 2),
 'seven_rings': lambda: 'cases 72 violations 0' in log and num(r'smallest slack ' + F)[0] > 0,
 'seven_clusters': lambda: .9 < num(r'random cases on a ring of six: ' + F)[0] <= 1,
 'seven_margin': lambda: near(num(r'zero at zeta=' + F), [.564, .5767, .8308], 1e-3) and near(num(r'3\.5: (?:np\.float64\()?' + F), [.813], .002) and near(num(r'J0 ' + F), [.044708], 1e-5) and num(r"3\.5: '" + F + r"'}  1/\(12 I\)")[0] > 5e23,
 'seven_plane': lambda: num(r'smallest dE/\(K M\) ' + F)[0] > .2 and every(num(r'dE/\(K M\) ' + F), lambda x: x > .2, 12),
 'seven_size': lambda: near(num(r'H_0=\S+ units = ' + F), [2.687e-11, 2.351e-11], 2e-13) and near(num(r'M needed for aM>1/2: ' + F), [1471, 420], 1) and every([x-3.4e-4 for x in num(r"0\.0001: " + F)], lambda x: x > 0),
 'seven_three_blocks': lambda: every(num(r'\|O psi~\|/lam\^2: end ' + F) + num(r'\|O psi~\|/lam\^2: end \S+ middle ' + F), lambda x: 0 < x < 7078, 4) and every(num(r'\|E psi~\|/lam\^2: end ' + F) + num(r'\|E psi~\|/lam\^2: end \S+ middle ' + F), lambda x: 0 < x < 29455, 4) and every(num(r'\|O O psi~\|/lam\^2 ends ' + F), lambda x: 0 < x < 998, 2),
 'seven_four_blocks': lambda: near(num(r' U = ' + F + r' K '), [.828418], 1e-4) and near(num(r'second order ' + F), [.828404], 1e-5),
 'seven_four_blocks_b': lambda: near(num(r'with the signs E\(pi\)-E\(0\) = ' + F), [.23756], 1e-4) and near(num(r'without the signs E\(pi\)-E\(0\) = ' + F), [-.438686], 1e-4),
 'four_constants': lambda: every(num(r'own series bound \S+ <= ' + F), lambda x: x < .2519932) and every(num(r'2Y\^2/0\.88 = ' + F), lambda x: x > .0256),
 'four_rotation_a': lambda: every(num(r'A=0 all: dE-formula ' + F), lambda x: abs(x) < 1e-10, 3) and ':False' not in log and every(num(r'Dl=1\.300 .*?/\|Y\|=' + F), lambda x: x > .1, 5),
 'four_rotation_b': lambda: every(num(r'cost/l_1=' + F), lambda x: 0 < x < .0256, 4),
}
ok = code == 0 and 'RESULT' in log and not re.search(r'Traceback|FAILED|STOP', log) and cond[name]()
print('passed' if ok else 'PROGRAM FAILED'); sys.exit(0 if ok else 1)
