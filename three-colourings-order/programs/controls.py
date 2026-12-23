# Altered claims files must be refused by both programs, each for the stated reason.   usage: controls.py <prog2 binary> <output folder>
import subprocess, sys, os
prog2, out = sys.argv[1], sys.argv[2]; base = open('claims.txt').read()
def sub(a, b):
    assert base.count(a) == 1, a
    return base.replace(a, b)
last = 'gauss 1/8 0.01\n'
cases = [                                                             # name, text, words that must occur in the refusal
 ('J below its true value 0.03996', sub('J 0.0403', 'J 0.0399'), 'J not below the claim'),
 ('growth constant too small', sub('lambda 420.4771', 'lambda 420.4770'), 'growth constant not below'),
 ('multiplier 1/20, J unchanged', sub('c 1/10', 'c 1/20'), 'J not below the claim'),
 ('multiplier 1/5', sub('c 1/10', 'c 1/5'), 'atom not above'),
 ('J too large to be useful', sub('J 0.0403', 'J 0.06'), 'atom not above'),
 ('K = 0.112, sharp', sub('sharp 0.115 0.005', 'sharp 0.112 0.0001'), 'atom not above'),
 ('K = 0.12, Gaussian', sub('gauss 1/8 0.01', 'gauss 0.12 0.0001'), 'atom not above'),
 ('atom 0.06 at K = 1/8', sub('sharp 1/8 0.05', 'sharp 1/8 0.06'), 'atom not above'),
 ('K = 0', sub('sharp 0.115 0.005', 'sharp 0 0.005'), 'outside the allowed range'),
 ('negative K', sub('sharp 0.115 0.005', 'sharp -0.115 0.005'), 'range|negative'),
 ('claim a = 0', sub('sharp 0.115 0.005', 'sharp 0.115 0'), 'outside the allowed range'),
 ('no line for J', sub('J 0.0403\n', ''), 'incomplete'),
 ('two lines for J', sub('J 0.0403\n', 'J 0.0403\nJ 0.0404\n'), 'repeated'),
 ('no claims', '\n'.join(l for l in base.split('\n') if not l.startswith(('sharp', 'gauss'))), 'incomplete'),
 ('unknown kernel', sub('gauss 1/8', 'other 1/8'), 'bad line'),
 ('unreadable number', sub('0.0403', '0.04x3'), 'unreadable'),
 ('zero denominator', sub('c 1/10', 'c 1/0'), 'zero|unreadable'),
 ('no file', None, 'No such file|not found')]
bad = 0
for i, (name, text, why) in enumerate(cases):
    f = os.path.join(out, 'altered_%02d.txt' % i)
    if text is not None: open(f, 'w').write(text)
    elif os.path.exists(f): os.remove(f)
    for prog, cmd in (('program 1', [sys.executable, '-I', '-B', 'prog1.py', f]), ('program 2', [prog2, f])):
        r = subprocess.run(cmd, capture_output=True, text=True); l = r.stdout.strip().split('\n')[-1]
        l = l.replace(f, 'altered_%02d.txt' % i)
        ok = r.returncode == 1 and 'REFUSED' in l and any(w in l for w in why.split('|')); bad += not ok
        print('%s | %s | %s' % (name, l.replace('RESULT ', ''), 'as expected' if ok else 'WRONG'))
    if os.path.exists(f): os.remove(f)
print('RESULT controls: %d altered inputs, %d wrong answers' % (len(cases), bad)); sys.exit(bad > 0)
