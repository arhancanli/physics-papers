# The section on equal sides: compares part-b.tex and the numbers about equal sides in winding-states.tex with the logs. usage: python3 partb_check.py LOGDIR
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs'); bad=[]; n=0
rd=lambda f: open(os.path.join(here,'..',f),encoding='utf-8').read()
B,A=rd('part-b.tex'),rd('winding-states.tex')
def log(name):
    p=os.path.join(logs,name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s=open(p,encoding='utf-8').read()
    if 'RESULT PASS' not in s or re.search(r'Traceback|MEMORY|CHECK$',s,re.M): bad.append('test not passed: '+name)
    return s
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def intex(t,what,T=B): ok(t in T,'the paper does not contain %s: %s'%(what,t))
one,two=log('partb_sizes_one'),log('partb_sizes_two')
r1={(m[0],m[1]):list(map(int,m[2:])) for m in re.findall(r'SIZE (\d) (\S+) \| .*?ln n >= (\d+), L >= 10\^(\d+) \| .*?ln n >= (\d+), L >= 10\^(\d+)',one)}
r2={(m[0],m[1]):list(map(float,m[2:])) for m in re.findall(r'SIZE (\d) (\S+) \| .*?ln n >= (\S+), log10 L >= (\S+) \| .*?ln n >= (\S+), log10 L >= (\S+) \(',two)}
ok(len(r1)==len(r2)==4,'four sizes')
for k in r1:
    ok(all(-.05<=a-b<=1.05+1e-4*b for a,b in zip(r1[k],r2[k])),'the two programs differ in the sizes %s'%(k,)); v=r1[k]
    intex('$%s$&$%s$&$%d$&$10^{%d}$&$%d$&$10^{%d}$\\\\'%(k[0],k[1],*v),'row of the table of sizes')
intex('$L\\ge10^{%d}$ at $U/J=0.1$ and $L\\ge10^{%d}$ at $U/J=1$'%(r1['2','0.1'][3],r1['2','1'][3]),'sizes in the abstract',A)
intex('need $L\\ge10^{%d}$, and a state of winding $1$ needs $L\\ge10^{%d}$; at $U/J=1$ the sizes are $10^{%d}$ and $10^{%d}$'%(r1['2','0.1'][1],r1['2','0.1'][3],r1['2','1'][1],r1['2','1'][3]),'sizes in Section 2',A)
z=re.findall(r'up to n=(\S+)',one); p=re.findall(r'PAIR .*?for n<=(\S+) \(a=0\) and up to n=exp\(\d+\)=(\S+) ',two); ok(len(z)==2 and [float(q[0]) for q in p]==[float(q) for q in z],'counterexample a=0')
if len(p)==2: intex('up to $n=2.4\\cdot10^4$','a=0'); ok(float(z[0])==2.4e4 and [math.floor(math.log10(float(q[1]))) for q in p]==[17,35],'wide cores'); intex('$n=10^{17}$ at $U/J=0.1$ and $n=10^{35}$ at $U/J=1$','wide cores')
s=log('partb_one_cube'); m=re.search(r'\(A\) min slack (\S+) control (\S+); \(B\) min slack (\S+) control (\S+)',s); ok(m and min(float(m[1]),float(m[3]))>0>max(float(m[2]),float(m[4])),'operator inequalities on six rotors')
if m: intex('slack $%.3f$ and $%.3f$'%(float(m[1]),float(m[3])),'slack')
q=re.findall(r'cost (\S+) <= (\S+)  control\(larger factor\) (\S+)',s); ok(len(q)==5 and all(float(a)<=float(b) for a,b,c in q) and sum(float(c)<-.1 for a,b,c in q)==4,'W_1, cost or control'); intex('violated in four of the five cases','control for W_1')
m=re.search(r'max (\S+), \|lap Y\|/bound max (\S+),',s); ok(m and max(float(m[1]),float(m[2]))<=1,'gradient of Y'); m=re.search(r'lines checked (\d+), wrong winding shift 0',s); ok(m,'twist')
if m: intex('$%s$ lines'%m[1],'lines')
m=re.findall(r'step per ln n: (\d\S+)',s); ok(len(m)==4 and abs(float(m[-1])-4*math.pi)<.1,'slope')
if m: intex('$%.2f$ per unit of $\\ln n$'%float(m[-1]),'slope')
s=log('partb_two_operators'); ok(len(re.findall(r'relative to D 0\.\d+',s))==4,'W_1 in the second set')
s=log('partb_two_saddle'); q=re.findall(r'SADDLE n=(\d+) heights (.*?)  minus 4 pi ln n: (\S+)',s); ok(len(q)==5,'saddles')
for a,b,c in q: intex('(%s,%.2f)'%(a,min(map(float,b.split()))),'height of the pass')
if q: intex(', '.join('$%.1f$'%float(c) for a,b,c in q[:-1])+' and $%.1f$'%float(q[-1][2]),'differences')
m=re.search(r'CONTROL g=0\.1 n=16: height (\S+), 4 pi ln n = (\S+)',s); ok(m and float(m[1])<float(m[2]),'control g=0.1')
if m: intex('$%.1f$, below $4\\pi\\ln16=%.1f$'%(float(m[1]),float(m[2])),'control g=0.1')
ok('winding 1: 0' in s,'control g=0.001')
if bad: print('\n'.join('BAD '+x for x in bad)); print('CHECK FAILED'); sys.exit(1)
print('CHECK PASSED (equal sides): %d comparisons'%n)
