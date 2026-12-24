# Reads the logs of all programs, checks every test and every control, and compares the numbers in the paper with the logs.
# usage: python3 check_paper.py LOGDIR [control]     exit status 0 only if everything agrees; with "control" one number of the paper is changed and the check must fail
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','winding-states.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: tex=tex.replace('$893$','$894$')
def log(name):
    p=os.path.join(logs,name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s=open(p,encoding='utf-8').read()
    if 'RESULT PASS' not in s or re.search(r'Traceback|MEMORY|CHECK$',s,re.M): bad.append('test not passed: '+name)
    return s
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def num(pat,s,what):
    m=re.search(pat,s)
    if not m: bad.append('not found: '+what); return float('nan')
    return float(m.group(1))
def intex(t,what): ok(t in tex,'the paper does not contain %s: %s'%(what,t))
def ten(x): return '10^{%d}'%math.floor(x)
# Table of finite rings, both programs, and the parameter file
a,b=log('table_one'),log('table_two')
par=[tuple(map(float,l.split())) for l in open(os.path.join(here,'table_parameters.txt')) if l[0]!='#']
kv=lambda l: dict(re.findall(r'(\w+)=([-+\de.]+)',l))
ra=[(tuple(map(float,l.split('|')[0].split()[1:])),kv(l)) for l in a.splitlines() if l.startswith('ROW')]
rb=[(tuple(map(float,l.split('|')[0].split()[1:])),kv(l),'all conditions hold' in l) for l in b.splitlines() if l.startswith('ROW')]
ok(len(ra)==len(rb)==len(par)==7,'seven rows')
for p,(q,u),(q2,v,good) in zip(par,ra,rb):
    ok(p==q==q2 and good,'parameters or conditions of row %s'%(p,))
    for key in ('I','F','log10t1','log10t2'): ok(abs(float(u[key])-float(v[key]))<=2e-3*max(1,abs(float(u[key]))),'the two programs differ: %s %s'%(p[:4],key))
    f=min(float(u['F']),float(v['F'])); t1,t2=(min(float(u[k]),float(v[k])) for k in ('log10t1','log10t2'))
    intex('$%d$&$%g$&$%d$&$%d$&$%d$&$%s$&$%s$&$%.2f$\\\\'%(p[0],p[1],p[2],p[3]*p[2],math.floor(f),ten(t1),ten(t2),math.ceil(float(v['current'])*100-1e-6)/100),'row %s'%(p[:4],))
# range of N/L
xa={(l.split()[1],l.split()[2]):(int(re.search(r'smallest N/L=(\d+)',l)[1]),int(re.search(r'as proved=(\d+)',l)[1])) for l in a.splitlines() if l.startswith('RANGE')}
xb={(l.split()[1],l.split()[2]):int(re.search(r'smallest N/L=(\d+)',l)[1]) for l in b.splitlines() if l.startswith('RANGE')}
ok(len(xa)==len(xb)==14,'range of N/L')
for d in '23':
    us=[u for (e,u) in xa if e==d]
    for u in us: ok(abs(xa[d,u][0]-xb[d,u])<=max(1,2e-3*xb[d,u]),'the two programs differ in the range %s %s'%(d,u))
    intex('$d=%s$, optimised'%d+''.join('&$%d$'%xa[d,u][0] for u in us),'optimised range'); intex('$d=%s$, $560/s_*^3$'%d+''.join('&$%d$'%xa[d,u][1] for u in us),'range as proved')
intex('$N/L\\ge%d$ at $U/J=0.1$ and $%d$ at $U/J=1$'%(xa['2','0.1'][0],xa['2','1'][0]),'range in the abstract')
intex('So $560/s^3$ is $%d$ there, and $%d$ at $U/J=1$'%(xa['2','0.1'][1],xa['2','1'][1]),'560/s^3 in the introduction')
i2,i3=num(r'I_2=(\S+)',a,'I_2'),num(r'I_3=(\S+)',a,'I_3'); intex('it is $%.2f$'%(1-i2*math.sqrt(.05)),'s'); ok(abs(i2-.6429)<2e-4 and abs(i3-.4554)<2e-4,'constants I_d')
# set one
s=log('one_operators'); m=re.findall(r'slab min slack (\S+) \(control cost/2: (\S+)\)  twist min slack (\S+) \(control (\S+)\)',s)
ok(m and min(float(m[-1][0]),float(m[-1][2]))>0>max(float(m[-1][1]),float(m[-1][3])),'operator inequalities or controls')
if m: intex('smallest slack is $%.4f$ and $%.4f$'%(float(m[-1][0]),float(m[-1][2])),'slack')
s=log('one_labels'); a1=num(r'slack (\S+)',s,'labels'); c=num(r'control (\S+)',s,'labels control'); ok(a1>0>c,'labels or control'); intex('slack $%.3f$'%a1,'labels')
s=log('one_tail'); x=num(r'local cases \d+ max\|\|e\^F P\|\|=(\S+)',s,'tail'); c=num(r'x1\.8\): max\|\|e\^F P\|\|=(\S+)',s,'tail control'); ok(x<=2<c,'tail or control'); intex('at most $%.2f$ (bound $2$)'%x,'tail')
# set two
s=log('two_winding'); m=re.search(r'tested (\d+), w differs .*?: (\d+); .*?: (\d+)',s); ok(m and m[2]=='0','winding')
if m: intex('In all of $%s$ fields'%m[1],'fields'); intex('in $%s$ of them'%m[3],'lines')
ok(re.search(r'slab lengths: tested (\d+), failures 0',s),'slab lengths')
h={int(i):(float(j),k) for i,j,k in re.findall(r'distance (\d+): min\|a\|=(\S+) .*? w=(-?\d+)',s)}; ok(h and h[8][1] in('0','-0') and h[12][0]<4/24 and h[16][1]=='-1','vortex pair')
s=log('two_rotors4'); x=max(float(z) for z in re.findall(r'\|e\^F P\|=([\d.]+)',s) or ['9']); c=num(r'slope doubled: largest \|e\^2F P\|=(\S+)',s,'rotor control'); ok(x<=2<c,'rotors'); intex('at most $%.3f$'%x,'rotors tail'); intex('With twice the slope it is $%.0f$'%c,'rotors control')
s=log('two_torus44'); m=re.findall(r'<1-\|a_B\|\^2>=(\S+) <= beta=(\S+) .*?slack (\S+) .*?half the cost (\S+)',s)
ok(len(m)==2 and all(float(q[0])<=float(q[1]) and float(q[2])>0>float(q[3]) for q in m),'torus 4x4')
if len(m)==2: intex('$%.3f\\le%.3f$ at $U/J=2$ and $%.3f\\le%.3f$ at $U/J=6$'%tuple(float(z) for q in m for z in q[:2]),'torus means')
s=log('two_action'); q=re.findall(r'smallest path/needed (\S+)',s); ok(len(q)==2 and min(map(float,q))>1,'paths')
if len(q)==2: intex('$%s$ and $%s$ times'%tuple(q),'paths')
s=log('two_grid'); x=num(r'spectral q=400 .*?max\|e\^F P\|=(\S+)',s,'grid'); y=max(float(z) for z in re.findall(r'three-point q=\d+ .*?max\|e\^F P\|=(\S+)',s) or ['9']); ok(y<=2<x,'grid control'); intex('up to $%.0f$ on a grid of $400$ points'%x,'grid control')
if bad: print('\n'.join('BAD '+x for x in bad)); print('CHECK FAILED'); sys.exit(1)
print('CHECK PASSED: %d comparisons'%n)
