# Compares two logs.  usage: python3 compare_logs.py out/x.log logs/x.log ; exit status 0 if they agree, 1 if not.
# They agree if the words and the number of numbers are the same and every number differs by at most 1e-7 + 1e-6*|reference|.
import re, sys
num=re.compile(r'[-+]?\d+\.?\d*(?:e[-+]?\d+)?')
a,b=(open(f).read() for f in sys.argv[1:3]); x,y=num.findall(a),num.findall(b)
same=num.sub('#',a)==num.sub('#',b) and len(x)==len(y) and all(abs(float(u)-float(v))<=1e-7+1e-6*abs(float(v)) for u,v in zip(x,y))
sys.exit(0 if same else 1)
