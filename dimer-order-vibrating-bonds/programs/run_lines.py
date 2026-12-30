"""Runs input lines with the certifying program, one process per line, and stops if the computer is busy (see guard.py).
    run_lines.py CERTIFY FILE.in NEW.log [identifier ...]             repeats the lines (all, or the given ones)
If the stored log logs/FILE.log exists, sum, growth rate and verdict are compared with it (tolerance 2e-3: another compiler may round differently)."""
import sys, os, subprocess, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
exe, fn, new = sys.argv[1:4]; ids = sys.argv[4:]; here = os.path.dirname(os.path.abspath(__file__)); L = open(fn).read().split('\n'); head = L[0].strip()
head = head if head == 'FREE' else os.path.join(os.path.dirname(os.path.abspath(fn)), head); old = {}; stored = os.path.join(here, 'logs', os.path.basename(fn)[:-3]+'.log')
if os.path.exists(stored): old = {l.split()[1]: l.split() for l in open(stored) if l.startswith(('RUN', 'SMALL'))}
get = lambda t, s: float(t[t.index(s)+1]); n = bad = diff = 0; t0 = time.time()
with open(new, 'w') as out:
    for l in L[1:]:
        t = l.split()
        if not t or (ids and t[1] not in ids): continue
        for k in range(60):
            try: guard(100); break
            except SystemExit as e: print(e, '- waiting', flush=True); time.sleep(10)
        else: sys.exit('REFUSED for ten minutes, stopped')
        p = subprocess.run([exe, 'v'], input=head+'\n'+l+'\n', capture_output=True, text=True); o = [z for z in p.stdout.split('\n') if z.startswith(('RUN', 'SMALL'))]; o = o[0] if o else 'NO OUTPUT '+t[1]
        out.write(o+'\n'); out.flush(); n += 1; ok = ' OK' in o; bad += not ok; q = old.get(t[1])
        if q and ok: diff += abs(get(o.split(), 'tot')-get(q, 'tot')) > 2e-3 or (t[0] == 'RUN' and abs(get(o.split(), 'rho')-get(q, 'rho')) > 2e-3)
        if not ok: print(o[:150], flush=True)
print('%s: %d lines, %d not accepted, %d different from the stored log, %.0f s' % (os.path.basename(fn), n, bad, diff, time.time()-t0)); print('RESULT', 'PASS' if n and not bad and not diff else 'FAIL'); sys.exit(0 if n and not bad and not diff else 1)
