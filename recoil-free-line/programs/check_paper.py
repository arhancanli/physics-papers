# Compares the logs of the two programs with each other and with every number of the paper that comes from them.
# usage: python3 check_paper.py [LOGDIR] [control]    exit status 0 only if everything agrees; with "control" one number of the paper is changed and the comparison must fail
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','recoil-free-line.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: assert tex.count('$0.829$')==1; tex=tex.replace('$0.829$','$0.839$')
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def text(t,what): ok(t in tex,'the paper does not contain %s: %s'%(what,t))
def read(name):
    s=open(os.path.join(logs,name+'.log'),encoding='utf-8').read(); ok('RESULT PASS failures 0' in s and not re.search(r'Traceback|CHECK FAILED|Warning|nan',s),'test not passed: '+name); return s
def lines(s,key): return [l for l in s.splitlines() if l.startswith(key+' ')]
a,b=read('program_one'),read('program_two')
# constants and the table
ok(lines(a,'CONST')==lines(b,'CONST'),'constants differ'); W,J3,J2=re.search(r'W3=(\S+) J3=(\S+) J2=(\S+)',a).groups()
text('$W_3=%s$, $J_3=%s$, $J_2=%s$'%(W,J3,J2),'constants')
ia,ib=[l for l in lines(a,'IRON') if 'T=' in l],lines(b,'IRON'); ok(ia==ib and len(ia)==4,'the two programs differ in the table')
for l in ia:
    T=re.search(r'T=(\d+)',l)[1]; v=[float(x) for x in re.findall(r'(?:ksigma|cos2|gauss)=(\S+)',l)]
    v=[x if i in (0,3) else math.floor(x*1000+1e-9)/1000 for i,x in enumerate(v)]          # lower bounds are rounded down
    text('$%s$%s&$%.3f$&$%.3f$&$%.3f$&&$%.3f$&$%.3f$\\\\'%((T,'' if T=='0' else ' K')+tuple(v)),'row T='+T)
k=float(re.search(r'IRON k=(\S+)',a)[1]); text('$\\abs k=%.3f\\cdot10^{10}\\,\\mathrm m^{-1}$ and a wave length of $%.2f$ \\AA'%(k/1e10,2*math.pi/k*1e10),'wave number')
ok(abs(float(re.search(r'free nucleus (\S+) meV',a)[1])-2)<.05,'recoil energy'); text('is about $2\\cdot10^{-3}$ eV','recoil energy')
# figure: every point; and the comparison with the grid sums of program two
fig={}
for l in lines(a,'FIG'):
    m=re.match(r'FIG T=(\S+) d=(\d) (.*?)  STATIC (\S+)',l); q=[p.split(':') for p in m[3].split()]; fig[m[1],m[2]]={float(x):float(y) for x,y in q}
    text(' '.join('(%s,%.3f)'%(x,float(y)) for x,y in q),'curve T=%s d=%s'%(m[1],m[2]))
ok(len(fig)==6,'six curves')
for l in lines(b,'S'):
    m=re.match(r'S T=(\S+) d=(\d) (.*)',l)
    for p in m[3].split():
        x,y=map(float,p.split(':'))
        if x in fig[m[1],m[2]]: ok(abs(y-fig[m[1],m[2]][x])<=2e-3,'the two programs differ at T=%s d=%s t=%g'%(m[1],m[2],x))
ok(abs(math.log(fig['0.7','2'][10]/fig['0.7','2'][90])/math.log(9)-.7/(2*math.pi))<.01,'power of the decay in the plane'); text('t^{-%.2f}'%(.7/(2*math.pi)),'power')
box=re.findall(r'L=\d+:(\S+)',lines(a,'PLANE-BOX')[0]); text('$%s$, $%s$, $%s$ and $%s$ for $L=5$, $20$, $80$ and $320$'%tuple(box),'boxes')
# tests and controls
for s,c,num in ((a,'ONE-ATOM',9),(b,'TWO-ATOM',6)):
    v=[float(x) for x in re.findall(r'=(-?\d\S*)',lines(s,c)[0])]; ok(len(v)==num and min(v)>=-1e-7,'margins '+c)
ok(float(re.search(r'defect of the identity (\S+)',b)[1])<1e-8,'identity'); c=[float(x) for x in re.findall(r'CONTROL.*?margin (\S+)',a)]; ok(len(c)==2 and max(c)<0,'controls')
m=re.search(r'CHAIN largest ratio to the bound: T>0 (\S+), T=0 (\S+)',a); text('the largest ratio of the two sides is $%.2f$; in the bound for $s_L(\\tau)$ behind Theorem~\\ref{thm:chain} it is $%.2f$'%(float(m[1]),float(m[2])),'chain')
text('largest ratio $%.2f$'%float(re.search(r'CONE largest ratio to the bound: (\S+)',a)[1]),'light cone'); text('$\\abs k\\sigma\\approx%s$'%re.search(r'k sigma = (\S+)',a)[1],'zero')
for x in bad[:20]: print('DIFFERENT:',x)
print('comparisons',n,'differences',len(bad)); print('RESULT','PASS' if not bad else 'FAIL'); sys.exit(bool(bad))
