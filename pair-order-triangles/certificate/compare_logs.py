"""Compares the logs of run_certificate.sh with the reference logs.  usage: python compare_logs.py REFERENCE_DIR NEW_DIR
The final verdicts must be equal; Gamma, J_0, Delta and c_Phi must agree to 1e-8 relative; the error bounds may differ."""
import os, re, sys
ref, new = sys.argv[1:3]
bad = 0
names = sorted(f for f in os.listdir(ref) if re.fullmatch(r'(row\d|control_\w+)_[ab]\.log', f))
num = lambda key, s: [float(x) for x in re.findall(key + r'=\[?(-?\d+\.\d+)', s)]
for f in names:
    a = open(os.path.join(ref, f)).read()
    p = os.path.join(new, f)
    b = open(p).read() if os.path.exists(p) else ''
    same = bool(b) and a.strip().splitlines()[-1] == b.strip().splitlines()[-1]
    for key in ('g>', 'at least g', 'J0', 'Delta', 'c_Phi'):
        x, y = num(key, a), num(key, b)
        same = same and len(x) == len(y) and all(abs(u - v) <= 1e-8 * max(1, abs(u)) for u, v in zip(x, y))
    for w in ('row', 'OK'), ('control', 'REFUSED'):
        if f.startswith(w[0]) and w[1] not in a.strip().splitlines()[-1]: same = False
    bad += not same
    if not same: print('DIFFERENT', f)
# programs A and B against each other
for f in names:
    if f.startswith('row') and f.endswith('_a.log'):
        a, b = [open(os.path.join(new, f[:-5] + s + '.log')).read() for s in 'ab']
        for key in ('J0', 'Delta', 'c_Phi'):
            x, y = num(key, a)[0], num(key, b)[0]
            if abs(x - y) > 1e-7 * max(1, abs(x)): bad += 1; print('A and B differ:', f, key, x, y)
print('%d logs compared, %d differences' % (len(names), bad))
sys.exit(1 if bad or not names else 0)
