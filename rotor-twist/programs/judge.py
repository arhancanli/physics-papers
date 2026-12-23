# Decides whether a finished piece has passed.  usage: python3 judge.py NAME LOGFILE EXITSTATUS ; exit status 0 = passed.
# Programs must end with status 0, print no error word and satisfy the conditions below, which are read from the numbers in the log.
import re, sys
name, log, code = sys.argv[1], open(sys.argv[2]).read(), int(sys.argv[3])
def num(pat): return [float(x) for x in re.findall(pat, log)]
def every(v, f): return len(v) > 0 and all(map(f, v))
if name.startswith('control_'):
    ok = code != 0 and re.search(r'^REFUSED', log, re.M) is not None
    print(('control refused' if ok else 'CONTROL NOT REFUSED')); sys.exit(0 if ok else 1)
F = r'([-+]?\d+\.?\d*(?:e[-+]?\d+)?)'
cond = {
 'check1_twist_1': lambda: every(num(r'RESULT \(M\) worst ' + F), lambda x: 0 < x <= 1) and every(num(r'x1\.3 = ' + F), lambda x: x > 1),
 'check1_twist_2': lambda: every(num(r'RESULT \(\*\) worst ' + F), lambda x: 0 < x <= 1) and every(num(r'allowed/1\.3 gives ' + F), lambda x: x > 1),
 'check1_twist_3': lambda: every(num(r'q=0 .*?min found ' + F), lambda x: x > -1e-8) and min(num(r'inf_h E\(A,h\)-E\(A,0\) = ' + F)) < -.1,
 'check1_thermal': lambda: every(num(r'RESULT \(\*\*\) worst ' + F), lambda x: 0 < x <= 1) and every(num(r'offset 0\.0: min slack parallelogram ' + F), lambda x: x > -1e-9)
     and every(num(r'offset 0\.0:.*?doubling ' + F), lambda x: x > -1e-9) and every(num(r'offset 0\.0:.*?U-monotone ' + F), lambda x: x > -1e-9) and every(num(r'offset 0\.0:.*?J-monotone ' + F), lambda x: x > -1e-9)
     and all(a <= b for a, b in zip(num(r'information ' + F), num(r'<= bound ' + F))) and len(num(r'information ' + F)) == 5,
 'check1_two_sites': lambda: every(num(r'RESULT \(\*\*\) two sites worst ' + F), lambda x: 0 < x <= 1) and every(num(r'without T n_j ' + F), lambda x: x > 1),
}
ok = code == 0 and re.search(r'^RESULT', log, re.M) is not None or name == 'check1_twist_3' and code == 0
ok = ok and not re.search(r'Traceback|FAILED|ABORT|STOP|does not fail', log) and cond.get(name, lambda: True)()
print('passed' if ok else 'PROGRAM FAILED'); sys.exit(0 if ok else 1)
