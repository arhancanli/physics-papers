# Compares two logs: same words, numbers equal up to 0.003 (absolute or relative); numbers below 1e-3 and lines on memory are not compared.
import re,sys
num=re.compile(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?')
def read(p): return [l for l in open(p).read().splitlines() if 'MB' not in l]
try: a,b=read(sys.argv[1]),read(sys.argv[2])
except OSError: sys.exit(1)
if len(a)!=len(b): sys.exit(1)
for x,y in zip(a,b):
    if num.sub('#',x)!=num.sub('#',y): sys.exit(1)
    for u,v in zip(map(float,num.findall(x)),map(float,num.findall(y))):
        if abs(u-v)>3e-3*max(1,abs(u),abs(v)): sys.exit(1)
