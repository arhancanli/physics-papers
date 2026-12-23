"""Controls for six colours: altered certificates must be refused by programs 3 and 4, each for the stated reason; two unaltered pieces must show no violated inequality.
usage: controls6.py PROG4 FOLDER   (writes altered files into FOLDER)"""
import sys, subprocess, os, re
prog4, out = sys.argv[1:3]; here = os.path.dirname(os.path.abspath(__file__))
L = open(os.path.join(here, '..', 'certificates', 'cert_q6.txt')).read().rstrip('\n').split('\n'); I = [i for i, l in enumerate(L) if l.startswith('I ')]+[len(L)]
hd = L[:3]; B = [L[I[j]:I[j+1]] for j in range(len(I)-1)]; J = len(B)-13            # B[J]: the interval with the smallest slack
def ed(b, i, f): c = b[:]; z = c[i].split(); f(z); c[i] = ' '.join(z); return c
def put(k, v): return lambda z: z.__setitem__(k, v)
row = lambda b, k: [i for i, l in enumerate(b) if l.startswith(k+' ')][0]
b = B[J]; z = b[0].split(); x = b[1].split(); i0 = [k for k, v in enumerate(x) if k and float(v) > 0][0]; g = b[2].split(); y = b[row(b, 'Y')].split()
W, G, Q, F = 'does not reach w0', 'gap between intervals', 'inequality fails', 'format'
tests = [                                                                              # name, header, intervals, reasons that must appear
 ('unaltered: first three intervals', hd, B[:3], {W}),
 ('unaltered: one interval alone', hd, [b], {W, G}),
 ('last interval removed', hd, B[:-1], {W}),
 ('fourth interval removed', hd, B[:3]+B[4:6], {W, G}),
 ('first interval begins at 0.0000001', hd, [ed(B[0], 0, put(1, '0.0000001'))]+B[1:3], {W, G}),
 ('level 51/100', ['q 6 level 51/100']+hd[1:], B[:3], {W, 'level is not 1/2'}),
 ('multiplier in the first interval, which begins at w = 0', hd, [ed(B[0], 1, put(1, '0.001000'))]+B[1:3], {W, 'multiplier at w = 0'}),
 ('negative multiplier', hd, [ed(b, 1, put(i0, '-'+x[i0]))], {W, G, 'negative multiplier'}),
 ('all infrared multipliers 0', hd, [ed(b, 1, lambda v: v.__setitem__(slice(1, None), ['0.000000']*(len(x)-1)))], {W, G, Q}),
 ('zeta changed by 0.02', hd, [ed(b, 0, put(3, '%.6f' % (float(z[3])+.02)))], {W, G, Q}),
 ('interval longer by 0.0002', hd, [ed(b, 0, put(2, '%.7f' % (float(z[2])+.0002)))], {W, G, Q}),
 ('interval moved down by 0.004', hd, [ed(ed(b, 0, put(2, '%.7f' % (float(z[2])-.004))), 0, put(1, '%.7f' % (float(z[1])-.004)))], {W, G, Q}),
 ('one value of y changed by 0.8', hd, [ed(b, row(b, 'Y'), put(5, '%.5f' % (float(y[5])+.8)))], {W, G, Q}),
 ('one value of g changed by 0.05', hd, [ed(b, 2, put(3, g[3].split(':')[0]+':%.6f' % (float(g[3].split(':')[1])+.05)))], {W, G, Q}),
 ('no functions P (cube, plane x1 = x2)', hd, [b[:row(b, 'D')]+['D 0']+b[row(b, 'S'):]], {W, G, Q}),
 ('no functions S (star, plane x1 = 0)', hd, [b[:row(b, 'S')]+['S 0']+b[row(b, 'Y'):]], {W, G, Q}),
 ('q = 7 in the header', ['q 7 level 1/2']+hd[1:], B[:2], F),
 ('unknown polynomial', [hd[0], hd[1].replace('sq:-2.0', 'cos:1'), hd[2]], B[:2], F),
 ('one class of g missing', hd, [ed(b, 2, lambda v: v.pop())], F)]
bad = 0; f = os.path.join(out, 'altered6.txt')
for name, h, bl, why in tests:
    open(f, 'w').write('\n'.join(h+sum(bl, []))+'\n'); res = []
    for cmd in ([sys.executable, '-I', '-B', os.path.join(here, 'prog3.py'), f], [prog4, f]):
        r = subprocess.run(cmd, capture_output=True, text=True); line = [t for t in r.stdout.split('\n') if t.startswith(('RESULT', 'wrong input'))]; ok = r.returncode in (1, 2) and len(line) == 1 and not r.stderr
        if why == F: ok = ok and ('REFUSED (format' in line[0] or line[0].startswith('wrong input')); s = 'format'
        else:
            m = re.search(r'smallest slack (\S+) : REFUSED \((.*?)\)', line[0]) if ok else None; ok = bool(m) and set(m.group(2).split(', ')) == why; s = 'slack '+(m.group(1) if m else '?')
        bad += not ok; res.append(('refused' if ok else 'NOT REFUSED FOR THIS REASON')+' ('+s+')')
    print('%-56s | %-62s | %s | %s' % (name, why if why == F else ', '.join(sorted(why)), *res)); sys.stdout.flush()
os.remove(f)
print('CONTROLS FOR SIX COLOURS:', 'ALL %d REFUSED FOR EXACTLY THE STATED REASONS' % len(tests) if not bad else '%d WRONG' % bad); sys.exit(1 if bad else 0)
