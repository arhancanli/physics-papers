# Compares two logs.  usage: python3 compare_logs.py out/x.log logs/x.log [TOL] ; exit status 0 if they agree, 1 if not.
# They agree if the words are the same, whole numbers are equal, and every decimal number differs by at most TOL + 1e-6*|reference|, TOL = 0.001.
# (The last printed digits of the floating-point tests depend on the computer and the libraries.)
import re, sys
tol = float(sys.argv[3]) if len(sys.argv) > 3 else 1e-3; num = re.compile(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?')
a, b = (open(f).read() for f in sys.argv[1:3]); x, y = num.findall(a), num.findall(b)
def close(u, v):
    if '.' not in u and '.' not in v and 'e' not in u + v: return int(u) == int(v)
    return abs(float(u) - float(v)) <= tol + 1e-6*abs(float(v))
sys.exit(0 if num.sub('#', a) == num.sub('#', b) and len(x) == len(y) and all(close(u, v) for u, v in zip(x, y)) else 1)
