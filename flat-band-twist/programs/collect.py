# Judges all pieces together: the tables "E ..." of holes.py and electrons.py must agree, and the numbers of random frames are added up.
import sys, re, glob, os
d = sys.argv[1]; bad = 0; n = 0; rows = 0
for f in sorted(glob.glob(os.path.join(d, 'holes_twist_*.log'))):
    a, b = ([l.split() for l in open(g) if l.startswith('E ')] for g in (f, f.replace('holes_', 'electrons_')))
    bad += len(a) != len(b) or not a
    for x, y in zip(a, b):
        rows += 1; bad += x[:4] != y[:4]
        for u, v in zip(','.join(x[4:]).split(','), ','.join(y[4:]).split(',')): n += 1; bad += abs(float(u)-float(v)) > 2.1e-6
tot = {}; low = []
for f in glob.glob(os.path.join(d, '*_random_*.log')) + glob.glob(os.path.join(d, '*_near_*.log')):
    s = open(f).read(); p = os.path.basename(f).split('_')[0]; tot[p] = tot.get(p, 0) + int(re.search(r': (\d+) frames', s).group(1)); r = re.search(r'V_1: ([\d.]+)', s); low += [float(r.group(1))] if r else []
print(f'both programs: {n} energies in {rows} rows, disagreements {bad}; random frames: holes {tot.get("holes")}, electrons {tot.get("electrons")}, smallest ratio {min(low):.6f}')
sys.exit(int(bad > 0 or tot.get('holes') != 2360 or tot.get('electrons') != 2360 or min(low) < 1))
