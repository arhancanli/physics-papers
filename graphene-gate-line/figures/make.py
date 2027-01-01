# writes the curves and the two tables of the paper from programs/logs (python -I figures/make.py)
import re,os
H=os.path.dirname(os.path.abspath(__file__)); rd=lambda n:open(H+'/../programs/logs/'+n).read().splitlines() if os.path.exists(H+'/../programs/logs/'+n) else []
tr={float(m[1]):m[2].split() for m in (re.match(r'TRACE line\s+(-?\d+) mV: (.*)',l) for l in rd('device.log')) if m}
st={0:'black,thick,dashed',60:'green!45!black,thick',80:'red!75!black,very thick',120:'blue!70!black,thick'}; o=''
for u in (0,60,80,120):
    if u in tr: o+='\\addplot[%s] coordinates {%s};\\addlegendentry{line %d mV}\n'%(st[u],' '.join('(%d,%s)'%(-100+4*i,g) for i,g in enumerate(tr[u])),u)
open(H+'/traces.tex','w').write(o)
nm={'base':'base device','base at 1 K':'base, 1 K','base at 10 K':'base, 10 K','base, line of the other sign':'base, line of the other sign','h 5':'line at 5 nm','h 20':'line at 20 nm','line 40 wide':'line 40 nm wide','D 50':'back gate at 50 nm','D 300, far back gate':'back gate at 300 nm','contacts -300':'contacts $-300$ meV','contacts +100, line negative':'contacts $+100$ meV','L 100':'$L=100$ nm','L 300':'$L=300$ nm','gate 1 nm below (D 1.4)':'graphite 1 nm below'}; o=''
for l in rd('device.log'):
    m=re.match(r'(.*?)\s*\| no line: lowest (\S+) at (\S+) mV \| line (\S+) mV: peak (\S+) at (\S+) mV, lowest left (\S+) right (\S+), ratio (\S+), half width (\S+) mV \| potential under the line (\S+),',l)
    if m: k=m[1].split(':')[0]; o+=nm.get(k,k)+' & '+' & '.join('$%s$'%m[i] for i in (2,3,4,11,5,6,7,8,9))+' \\\\\n'
open(H+'/devices.tex','w').write(o); o=''
for l in rd('puddles.log'):
    m=re.match(r'(.*), rms (\S+) meV.*<=3: mean (\S+), (\S+) to (\S+); without line at mu=0: mean (\S+); strips with a peak (\d+) of 24, without line voltage (\d+)',l)
    if m: o+='%s & $%s$ & $%s$ & $%s$ to $%s$ & $%s$ & $%s$ of $24$ & $%s$ of $24$ \\\\\n'%tuple(m.groups())
open(H+'/puddles.tex','w').write(o or 'run not finished & & & & & & \\\\\n')
