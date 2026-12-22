"""Runs program C on small cylinders.  usage: upper_c.py BINARY SCRATCHFILE LATTICE:p,q,r:CELLS ..."""
import math, os, re, subprocess, sys
here = os.path.dirname(os.path.abspath(__file__)); binary, tmp = sys.argv[1:3]
for spec in sys.argv[3:]:
    lat, h, M = spec.split(':'); g = subprocess.run([sys.executable, '-IB', os.path.join(here, 'order_c.py'), lat, h, M], capture_output=True, text=True)
    if g.returncode: sys.exit(g.stderr)
    with open(tmp, 'w') as f: f.write(g.stdout)
    r = subprocess.run([binary, tmp, '2.5e-7', '30', '2'], capture_output=True, text=True)
    if r.returncode or not r.stdout: sys.exit('failed: '+r.stderr)
    m = re.search(r'N=(\d+) .*<= g <= ([\d.]+)', r.stdout.strip().splitlines()[-1]); print(f'RESULT upper C {lat} ({h}) N={m[1]}: W <= {math.ceil(float(m[2])*1e6)/1e6:.6f} (single precision)', flush=True)
