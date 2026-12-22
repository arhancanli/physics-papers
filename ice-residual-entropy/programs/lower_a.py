"""Lower bound, program A.  usage: lower_a.py BINARY SCRATCHFILE LATTICE n1,n2,... [both]
W >= 1.5 (lam(R+0)/lam(R))^(1/2) with R = the first n columns of columns.json; lam per layer, in the loop form.
Relative rounding error of one step below 1e-12; the ratio is lowered by 1e-11 and the decimals are cut.
Control 'both': columns on both sides of the column 0. The program refuses such a set and shows the wrong value it would give."""
import json, math, os, subprocess, sys
NB = [(-1, 0), (0, -1), (1, 0), (0, 1)]
earlier = lambda c: c[1] < 0 or (c[1] == 0 and c[0] < 0)

def sweep(cells):
    """an order of the columns with few pending bonds"""
    best = None
    for a, b in ((1, .01), (.01, 1), (1, 1.01), (1, -.99), (1, .5), (-.5, 1), (1, .3), (1, -.01), (.5, 1), (1, -.5)):
        o = sorted(cells, key=lambda c: a*c[0]+b*c[1]); ix = {c: i for i, c in enumerate(o)}
        m = max(sum(ix.get((c[0]+d[0], c[1]+d[1]), -1) > i for c in o[:i+1] for d in NB) for i in range(len(o)))
        if best is None or m < best[0]: best = (m, o)
    return best[1]

def lam(lat, cells):
    o = sweep(cells); ix = {c: i for i, c in enumerate(o)}
    with open(sys.argv[2], 'w') as f:
        print(lat, len(o), file=f)
        for c in o: print(*[ix.get((c[0]+d[0], c[1]+d[1]), -1) for d in NB], file=f)
    r = subprocess.run([sys.argv[1], sys.argv[2], '1e-9', '2'], capture_output=True, text=True)
    if r.returncode: sys.exit('failed: '+r.stdout)
    return [float(x) for x in r.stdout.split()[2:]]

lat = sys.argv[3]; per = 2 if lat == 'H' else 1
sets = [[tuple(c) for c in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'columns.json')))[lat]][:int(n)] for n in sys.argv[4].split(',')]
control = len(sys.argv) > 5
if control: sets = [[(-1, 0), (0, -1), (1, -1), (-1, 1), (1, 0), (0, 1), (-1, -1), (1, 1)]]
for R in sets:
    lo, hi = lam(lat, R+[(0, 0)])[0], lam(lat, R)[1]
    W = 1.5*(lo/hi*(1-1e-11))**(1/(2*per)); cut = math.floor(W*1e8)/1e8
    if control or not all(map(earlier, R)):
        print(f'REFUSED {lat}: a column of R does not come before the column 0 (the formula would give {cut:.4f})'); sys.exit(1)
    print(f'RESULT lower A {lat} columns {len(R)}: W >= {cut:.8f}', flush=True)
