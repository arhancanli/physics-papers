# Decides whether a finished piece has passed.  usage: python3 judge.py NAME LOGFILE EXITSTATUS ; exit status 0 = passed.
# A program must end with status 0, print RESULT and no error word, and the numbers in its log must satisfy the conditions below.
import re, sys
name, log, code = sys.argv[1], open(sys.argv[2]).read(), int(sys.argv[3])
F = r'([-+]?\d+\.?\d*(?:e[-+]?\d+)?)'
def num(pat): return [float(x) for x in re.findall(pat, log)]
def every(v, f, n=1): return len(v) >= n and all(map(f, v))
if name.startswith('control_'):
    ok = code != 0 and len(re.findall(r'^REFUSED', log, re.M)) == 3 and not re.search(r'^CERTIFIED|Traceback', log, re.M)
    print('control refused' if ok else 'CONTROL NOT REFUSED'); sys.exit(0 if ok else 1)
def falls(v, f): return len(v) > 1 and all(abs(b) < f*abs(a) for a, b in zip(v, v[1:]))
def two_protocol():
    c = log.split('CASE ')[1:]; ok = len(c) == 2
    for q in c:
        ok = ok and falls([float(x) for x in re.findall(r'rounds +\d+ simulated .*?difference ' + F, q)], .5)
    ctl = [float(x) for x in re.findall(r'CONTROL real +rounds +\d+ difference ' + F, log)]
    tim = [float(x) for x in re.findall(r'CONTROL timeorder rounds +\d+ difference ' + F, log)]
    ev = [float(x) for x in re.findall(r'CONTROL noeven .*?factor error ' + F, log)]
    hop = [float(x) for x in re.findall(r'simulated .*?hopping factor error ' + F, log)]
    return ok and every(ctl, lambda x: abs(x) > 1e-2, 2) and len(tim) == 2 and abs(tim[1]) > 1e-2 and every(ev, lambda x: x > 5e-4, 2) and every(hop, lambda x: x < 1e-11, 7)
cond = {
 'constants_ball': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 13 and 'REFUSED' not in log,
 'constants_integer': lambda: len(re.findall(r'^CERTIFIED', log, re.M)) == 12 and 'REFUSED' not in log,
 'figures': lambda: every(num(r'smallest X \+ Y: ' + F), lambda x: x >= 1),
 'one_protocol': lambda: falls(num(r'rounds \d+ simulated .*?difference ' + F), .5) and every(num(r'CONTROL .*?difference ' + F), lambda x: x > 1e-4),
 'one_measurement': lambda: falls(num(r'errors E\[S wbar\] ' + F), .5) and falls(num(r'E\[w wbar\] ' + F), .5) and every(num(r'minus 1/2: ' + F), lambda x: abs(x) < 1e-12)
     and every(num(r'violations (\d+)'), lambda x: x == 0, 5) and every(num(r'first order without field ' + F), lambda x: 0 < x < 1, 5) and every(num(r'Omega\^2-W0 ' + F), lambda x: x > -1e-9, 5),
 'one_flux': lambda: every(num(r'holonomy lemma: violations (\d+)'), lambda x: x == 0) and every(num(r'min ratio ' + F), lambda x: x >= 1) and every(num(r'1\.3\*2pi: ' + F), lambda x: x < 1),
 'two_protocol': two_protocol,
 'two_diagonalisation': lambda: every(num(r'violations (\d+)'), lambda x: x == 0, 3) and every(num(r'min spec H_A\(h\) - E\(0\): ' + F), lambda x: x > -1e-9, 2)
     and every(num(r'max gain/energy = ' + F), lambda x: x > 1, 2) and every(num(r'pure gauge: ?' + F), lambda x: abs(x) < 1e-9, 3) and every(num(r'at t = 0\.01, 0\.1, 1: \[ *' + F), lambda x: x > 0, 3),
 'two_sizes': lambda: every(num(r'ratio ' + F), lambda x: 0 < x <= 1, 12) and every(num(r'factor 1 gives ' + F), lambda x: x > 0, 4) and every(num(r'factor 0\.\d+ gives ' + F), lambda x: x < 0, 4),
 'two_flux': lambda: every(num(r'runs \d+ violations (\d+)'), lambda x: x == 0) and every(num(r'plaquettes ' + F), lambda x: x > -1e-6) and every(num(r'wrong sign of beta \(must be negative\): ' + F), lambda x: x < -1),
}
ok = code == 0 and re.search(r'^RESULT|^ *rounds', log, re.M) is not None and not re.search(r'Traceback|FAILED|PROBLEM|STOP', log) and cond[name]()
print('passed' if ok else 'PROGRAM FAILED'); sys.exit(0 if ok else 1)
