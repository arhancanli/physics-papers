"""usage: compare_logs.py new reference. Same words, numbers equal up to 2e-4 absolute plus 2e-4 relative."""
import re
import sys
num = re.compile(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?')
a, b = (open(f).read() for f in sys.argv[1:3])
same = num.sub('#', a).split() == num.sub('#', b).split()
x, y = ([float(v) for v in num.findall(t)] for t in (a, b))
sys.exit(0 if same and len(x) == len(y) and all(abs(p-q) <= 2e-4+2e-4*abs(q) for p, q in zip(x, y)) else 1)
