# Decides whether a finished piece has passed.  usage: python3 judge.py NAME LOGFILE EXITSTATUS ; exit status 0 = passed.
# A program must end with status 0, print RESULT and no error word, and the numbers in its log must satisfy the conditions below. A control passes if every false statement is refused.
import re, sys
name, log, code = sys.argv[1], open(sys.argv[2]).read(), int(sys.argv[3])
F = r'([-+]?\d+\.?\d*(?:e[-+]?\d+)?)'
def num(pat): return [float(x) for x in re.findall(pat, log)]
def every(v, f, n=1): return len(v) >= n and all(map(f, v))
def falls(v, f, n=2): return len(v) >= n and all(abs(b) < f*abs(a) for a, b in zip(v, v[1:]))
if name.startswith('control_'):
    ok = code == 1 and len(re.findall(r'^REFUSED', log, re.M)) == {'one_table': 8, 'two_table': 8, 'one_constants': 5, 'two_constants': 5, 'one_polynomials': 2, 'two_polynomials': 1}[name[8:]] and not re.search(r'^CERTIFIED|Traceback', log, re.M) and 'RESULT' in log
    print('control refused' if ok else 'CONTROL NOT REFUSED'); sys.exit(0 if ok else 1)
def pairs(a, b): x, y = num(a), num(b); return len(x) == len(y) > 0 and all(p <= q for p, q in zip(x, y))
def lists(pat): return [[float(z.strip(" '")) for z in x.split(',')] for x in re.findall(pat, log, re.M)]
cond = {
 'one_table': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 30 and not re.search(r'^REFUSED', log, re.M),
 'two_table': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 30 and not re.search(r'^REFUSED', log, re.M),
 'one_constants': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 5 and not re.search(r'^REFUSED', log, re.M),
 'two_constants': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 6 and not re.search(r'^REFUSED', log, re.M),
 'one_polynomials': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 2 and not re.search(r'^REFUSED', log, re.M),
 'two_polynomials': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 2 and not re.search(r'^REFUSED', log, re.M),
 'one_protocol': lambda: len(lists(r'rounds: \[(.*?)\]')) == 4 and all(falls(v, .7, 4) and abs(v[-1]) < 1e-5 for v in lists(r'rounds: \[(.*?)\]')) and every(num(r'between sublattices ' + F), lambda x: abs(x) > 3e-4, 2)
     and every(num(r'^  T \S+ ratio ' + F), lambda x: 0 < x <= 1, 4) and '0.95 x bound violated' in log,
 'one_correlations': lambda: every(num(r'left/right max ' + F), lambda x: 0 < x <= 1, 4) and every(num(r'^T 1\.58 .*?first term ' + F), lambda x: x > 1) and every(num(r'^T 1\.58 .*?dropped ' + F), lambda x: x > 1),
 'one_plaquette': lambda: every(num(r'smallest \(left-right\)/left ' + F), lambda x: x >= 0) and every(num(r'left-right\)/sum\|psi\|\^2 ' + F), lambda x: x > -1e-9) and every(num(r'alone gives ' + F), lambda x: x < -1e-3)
     and every(num(r'value\)/\(bound\) ' + F), lambda x: x >= 1) and every(num(r'violations (\d+)'), lambda x: x == 0),
 'one_smooth': lambda: falls(num(r'm 1\.6 .*?error ' + F), .5, 3) and falls(num(r'm 0\.8 .*?error ' + F), .5, 3) and pairs(r'^m .*?sigma = \.9: ' + F, r'^m .*?bound ' + F) and every(num(r'CONTROL rough .*?error ' + F), lambda x: x > .3),
 'one_closing': lambda: every(num(r'largest relative error ' + F), lambda x: x < 1e-5) and every(num(r'changed by 0.05\) ' + F), lambda x: x > 1e-3),
 'two_records': lambda: every(num(r'slack of one outcome ' + F), lambda x: x >= 0, 5) and every(num(r'\+-\S+ ratio ' + F), lambda x: 0 < x < 1.05, 5)
     and every([abs(float(a)-float(b))-4*float(c) for a, b, c in re.findall(r'gain-noise (\S+) measured (\S+)\+-(\S+)', log)], lambda x: x < 1e-3, 5),
 'two_matrix': lambda: every(num(r"'a': " + F), lambda x: x >= 0) and every(num(r"'b': " + F), lambda x: x <= 1) and every(num(r"'c1': " + F), lambda x: x >= 1) and every(num(r"'c2': " + F), lambda x: x <= 1) and every(num(r"'d': " + F), lambda x: x < 1e-9)
     and every(num(r"'e': " + F), lambda x: x >= 0) and every(num(r"'ctrl': " + F), lambda x: x > 1),
 'two_protocol': lambda: falls(num(r'rounds .*?formula [-\d.]+, diff ' + F + r' \| energy'), .6, 4) and falls(num(r'energy destroyed .*?diff ' + F), .6, 4) and every(num(r'reversed, 96 rounds: diff ' + F), lambda x: abs(x) > 1e-5) and every(num(r'energy diff ' + F), lambda x: abs(x) > 1e-4),
 'two_smooth': lambda: pairs(r'smooth .*?at sig=\.9: ' + F, r'smooth .*?\(1-delta\) = ' + F) and every(num(r'smooth .*?U-\(1-delta\)D Pi = ' + F), lambda x: x > 0, 8) and every([a-b for a, b in zip(num(r'rough .*?at sig=\.9: ' + F), num(r'rough .*?\(1-delta\) = ' + F))], lambda x: x > 0),
}
def num(pat): return [float(x) for x in re.findall(pat, log, re.M)]
ok = code == 0 and re.search(r'^RESULT', log, re.M) is not None and not re.search(r'Traceback|FAILED|PROBLEM|STOP', log) and cond[name]()
print('passed' if ok else 'PROGRAM FAILED'); sys.exit(0 if ok else 1)
