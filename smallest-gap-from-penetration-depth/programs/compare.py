# compares the numbers of two logs line by line
import re,sys
f=lambda p:[l for l in open(p) if 'peak' not in l and 'Warn' not in l and l.strip()]
a,b=f(sys.argv[1]),f(sys.argv[2]); q=re.compile(r'[-+]?\d*\.?\d+(?:e[-+]?\d+)?'); d=[]
for x,y in zip(a,b):
    u,v=q.findall(x),q.findall(y)
    if len(u)!=len(v) or any(abs(float(s)-float(t))>max(.003,.03*abs(float(s))) for s,t in zip(u,v)): d.append((x[:90],y[:90]))
print(sys.argv[1].split('/')[-1],len(a),'lines, different:',len(d)+abs(len(a)-len(b)))
for x in d[:3]: print('  ',x)
sys.exit(1 if d or len(a)!=len(b) else 0)
