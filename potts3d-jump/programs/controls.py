"""Control runs that must be refused, each for the stated reason, by both programs. usage: controls.py PROG2 FOLDER   (writes altered files into FOLDER)"""
import sys, subprocess, os
prog2, out = sys.argv[1:3]; here = os.path.dirname(os.path.abspath(__file__)); cert = lambda q: open(os.path.join(here, '..', 'certificates', 'cert_q%d.txt' % q)).read().split('\n')
def head(L, **k):
    h = L[0].split()
    for a, b in k.items(): h[h.index(a)+1] = b
    return [' '.join(h)]+L[1:]
def field(L, line, i, v): w = L[line].split(); w[i] = v; return L[:line]+[' '.join(w)]+L[line+1:]
L7, L8 = cert(7), cert(8); R = int(L7[0].split()[5]); last = 2+2*(R-1); B = 'inequality fails'; W = L7[last].split()
i = max(range(3, 7), key=lambda k: float(W[k]))                     # largest multiplier of the last interval
tests = [
 ('q = 2 (Ising) with the certificate of q = 7', head(L7, q='2'), B),
 ('q = 2 (Ising) with the certificate of q = 8', head(L8, q='2'), B),
 ('q = 3 with the certificate of q = 7', head(L7, q='3'), B),
 ('q = 6 with the certificate of q = 7', head(L7, q='6'), B),
 ('q = 6 with the certificate of q = 8', head(L8, q='6'), B),
 ('q = 7 with the certificate of q = 8', head(L8, q='7'), B),
 ('level 0.3 in place of 0.5', head(L7, t='0.300000'), B),
 ('level 0.7 in place of 0.5', head(L7, t='0.700000'), B),
 ('last interval made longer by 0.01', field(L7, last, 1, '%.7f' % (float(W[1])+.01)), B),
 ('zeta changed by 0.2 in the last interval', field(L7, last, 2, '%.6f' % (float(W[2])+.2)), B),
 ('largest multiplier of the last interval set to 0', field(L7, last, i, '0.000000'), B),
 ('all weights y of the last interval set to 0', L7[:last+1]+[' '.join(['0.00000']*738)]+L7[last+2:], B),
 ('largest multiplier of the last interval negative', field(L7, last, i, '-'+W[i]), 'negative multiplier'),
 ('a multiplier in the first interval, which starts at w = 0', field(L7, 2, 3, '0.100000'), 'multiplier at w = 0'),
 ('interval number 10 removed', head(L7[:20]+L7[22:], rows=str(R-1)), 'gap between intervals'),
 ('last interval removed', head(L7[:last]+L7[last+2:], rows=str(R-1)), 'does not reach w0'),
 ('last line missing', L7[:last+1]+[''], 'format')]
bad = 0; f = os.path.join(out, 'altered.txt')
for name, text, reason in tests:
    open(f, 'w').write('\n'.join(text)); res = []
    for cmd in ([sys.executable, '-I', '-B', os.path.join(here, 'prog1.py'), f], [prog2, f]):
        r = subprocess.run(cmd, capture_output=True, text=True); line = [z for z in r.stdout.split('\n') if z.startswith('RESULT')]
        ok = r.returncode == 1 and len(line) == 1 and 'REFUSED' in line[0] and reason in line[0]; bad += not ok
        s = line[0].split('smallest slack ')[1].split(' :')[0].strip('[]').split(' +')[0] if line and 'smallest slack' in line[0] else '-'
        res.append(('refused' if ok else 'NOT REFUSED FOR THIS REASON')+' (slack '+s+')')
    print('%-60s %-24s | %s | %s' % (name, reason, *res)); sys.stdout.flush()
os.remove(f)
for args, name in ((['formula:17:1.4091'], 'closed formula, q = 17'), (['formula:18:1.30'], 'closed formula, q = 18, w = 1.30'), (['formula:2:1.0'], 'closed formula, q = 2')):
    r = [subprocess.run(c+args, capture_output=True, text=True) for c in ([sys.executable, '-I', '-B', os.path.join(here, 'prog1.py')], [prog2])]
    ok = all(x.returncode == 1 and B in x.stdout for x in r); bad += not ok; print('%-60s %-24s | %s' % (name, B, 'refused by both' if ok else 'NOT REFUSED'))
print('CONTROLS:', 'ALL REFUSED FOR THE STATED REASON' if not bad else '%d FAILED' % bad); sys.exit(1 if bad else 0)
