# compares recomputed matrix entries (file written by engine_M.py) with the stored ones: the balls must overlap. Usage: matrix_check.py new.jsonl fam01
import sys, os, json, glob; from flint import arb
H = os.path.dirname(os.path.abspath(__file__)); key = lambda d: (d['A'], d['i'], d['B'], d['j'], d['w']); old = {key(json.loads(l)): json.loads(l) for f in glob.glob(H+'/data/mat/%s_*.jsonl' % sys.argv[2]) for l in open(f)}
new = [json.loads(l) for l in open(sys.argv[1])]; ok = len(new) > 0 and all((arb(d['mid'])+arb(0, d['rad'])).overlaps(arb(old[key(d)]['mid'])+arb(0, old[key(d)]['rad'])) for d in new); print('RESULT matrix entries of %s recomputed: %d, stored values %s' % (sys.argv[2], len(new), 'agree OK' if ok else 'DIFFER FAIL'))
