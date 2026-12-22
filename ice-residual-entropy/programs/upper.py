"""Upper bounds.  usage: upper.py a|b BINARY SCRATCHFILE LATTICE p,q,r CELLS STEPS CLAIM [options of the binary]
Writes the gates with order_a.py or order_b.py, runs the binary, and compares its fraction P/Q with the claimed seven decimals d/10^7:
W <= (P/Q)^(1/k) <= d/10^7, k = number of oxygens, is the statement P 10^(7k) <= Q d^k about integers.
A value below the proved lower bound of the lattice is refused as well (it means that the wrong sector was used)."""
import os, subprocess, sys
LOWER = {'H': 1.5070250, 'C': 1.5069533}
which, binary, tmp, lat, h, M, J, claim = sys.argv[1:9]; here = os.path.dirname(os.path.abspath(__file__)); extra = sys.argv[9:]
g = subprocess.run([sys.executable, '-IB', os.path.join(here, f'order_{which}.py'), lat, h, M], capture_output=True, text=True)
if g.returncode: sys.exit(g.stderr)
with open(tmp, 'w') as f: f.write(g.stdout)
r = subprocess.run([binary, tmp, J]+(['2'] if which == 'a' else [])+extra, capture_output=True, text=True); line = r.stdout.strip()
if r.returncode: print(line); sys.exit(1)
d = dict(x.split('=') for x in line.split()); P, Q = map(int, d['ratio'].split('/')); k = int(d['oxygens']); digits = int(claim.replace('.', ''))
assert len(claim) == 9 and digits < 2*10**7
lo, hi = 10**10, 3*10**10                         # for information: the bound with ten decimals, rounded up
while hi-lo > 1: mid = (lo+hi)//2; lo, hi = (lo, mid) if P*10**(10*k) <= Q*mid**k else (mid, hi)
text = f"upper {which.upper()} {lat} ({h}) N={d['N']} sector {d['sector']}: W <= {hi//10**10}.{hi%10**10:010d}"
if hi/10**10 < LOWER[lat]: print(f'REFUSED {text}, smaller than the proved lower bound {LOWER[lat]:.7f}'); sys.exit(1)
if P*10**(7*k) > Q*digits**k: print(f'REFUSED {text}, the claim {claim} does not follow'); sys.exit(1)
print(f"RESULT {text} | {P}/{Q} over {k} oxygens, largest entry {d['largest']}, {d['dimension']} states | claim {claim} proved")
