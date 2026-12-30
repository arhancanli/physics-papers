"""Repeats nodes of the static chain with ring_bound: every stored number must not exceed the new lower bound of the ring energy by more than 5e-6.
(Both are lower bounds; the iteration that finds the positive vector stops at an accuracy of 3e-6 per site and depends slightly on the compiler.)
    ring_check.py RING_BOUND inputs/nodes.txt SITES [number of nodes]"""
import sys, os, json, subprocess
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from guard import guard
guard(100); L = sys.argv[3]; N = [tuple(map(float, l.split()[1:])) for l in open(sys.argv[2]) if l.startswith(L+' ')]; k = int(sys.argv[4]) if len(sys.argv) > 4 else len(N); N = N[::max(1, len(N)//k)][:k]
p = subprocess.run([sys.argv[1], L], input='\n'.join('%r %r' % (s, m) for s, m, v in N)+'\n', capture_output=True, text=True); O = [json.loads(l) for l in p.stdout.split('\n') if l.startswith('{')]
d = [v-o['t'] for (s, m, v), o in zip(N, O)]; bad = sum(x > 5e-6 for x in d); print('ring of %s sites: %d nodes, stored value above the new bound by more than 5e-6 in %d; largest stored - new %.1e, smallest %.1e' % (L, len(O), bad, max(d), min(d)))
ok = len(O) == len(N) and not bad; print('RESULT', 'PASS' if ok else 'FAIL'); sys.exit(0 if ok else 1)
