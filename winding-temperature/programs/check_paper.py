# Reads the logs of all programs, checks every test and every control, and compares the numbers in the paper with the logs.
# usage: python3 check_paper.py LOGDIR [control]     exit status 0 only if everything agrees; with "control" one number of the paper is changed and the check must fail
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','winding-temperature.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: tex=tex.replace('$1.28$','$1.29$')
flat=re.sub(r'\s+',' ',tex)
def log(name):
    p=os.path.join(logs,name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s=open(p,encoding='utf-8').read()
    if not re.search(r'^RESULT PASS',s,re.M) or re.search(r'Traceback|MEMORY|FAIL|CHECK$',s,re.M): bad.append('test not passed: '+name)
    return s
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def intex(t,what): ok(re.sub(r'\s+',' ',t) in flat,'the paper does not contain %s: %s'%(what,t))
def nums(pat,s,what):
    m=re.search(pat,s)
    if not m: bad.append('not found: '+what); return [float('nan')]*9
    return [float(x) for x in m.groups()]
kv=lambda l: dict(re.findall(r'(\w+)=([-+\w.]+)',l))
a,b=log('one_tables'),log('two_tables')
def pairs(key,count):
    x,y=([l for l in s.splitlines() if l.startswith(key+' ')] for s in (a,b)); ok(len(x)==len(y)==count,'number of lines '+key); return [(p,q) for p,q in zip(x,y)]
def close(p,q,keys,tol=2e-4):
    for k in keys: u,v=float(kv(p)[k]),float(kv(q)[k]); ok((u!=u and v!=v) or abs(u-v)<=tol*max(1,abs(u)),'the two programs differ: %s in %s'%(k,p[:60]))
down=lambda x,k: math.floor(x*10**k+1e-9)/10**k
up=lambda x,k: math.ceil(x*10**k-1e-9)/10**k
# range (Table 1), and the curves of Figure 1 at the same points
G=0.2527310099; edge=[]
for p,q in pairs('EDGE',10):
    close(p,q,['Tmax'],1e-5); U=float(kv(p)['U']); t=min(float(kv(p)['Tmax']),float(kv(q)['Tmax'])); edge.append((U,t))
    if U==0: close(p,q,['Umax'],1e-5); intex('$U<7.91J$','the end of the range'); ok(7.91<=float(kv(p)['Umax'])<7.92,'Umax'); intex('$J/(2G_3)=1.978\\,J$','T for U to 0')
    else: y=math.atanh(math.sqrt(G*U/2)); ok(abs(math.tanh(y)/(2*G*y)-t)<1e-4,'curve of the figure at U=%g'%U)
edge.sort(); intex('$T/J$ up to&'+'&'.join('$%.2f$'%down(t,2) for U,t in edge)+'\n','Table 1')
w=pairs('WINDOW',5); p,q=w[0]; close(p,q,['Umax','Tmax','T'],3e-3); u,t,r=nums(r'Umax=(\S+) .*?Tmax=(\S+) ; smallest T/U=(\S+)',p,'window'); ok(1.58<u<1.591 and 0.989<=t<0.99 and 0.136<=r<0.137,'window'); intex('This needs $U<1.59J$, $T<0.989J$ and $T>0.136\\,U$','window')
for p,q in w[1:]:
    u,v=(nums(r'U=(\S+) from (\S+) to (\S+)',z,'window') for z in (p,q)); ok(max(abs(x-y) for x,y in zip(u,v))<2e-4,'the two programs differ: '+p)
    if u[0]==1: intex('at $U=J$ it is the interval $%.2f<T/J<%.2f$'%(up(u[1],2),down(u[2],2)),'window at U=J')
# Table 2
life,cur=[],[]
for p,q in pairs('RATIO',11):
    close(p,q,['s','life','current'],2e-5); f=lambda k: max(float(kv(z)[k]) for z in (p,q)); key=(kv(p)['U'],kv(p)['T'])
    if key in (('0.1','0.1'),('0.1','0.25'),('0.1','0.5'),('0.1','1'),('1','0.25'),('1','0.5'),('1','1'),('1','1.5')):
        x=f('life'); life.append('$%.1f$'%up(x,1) if x<100 else '$%d$'%math.ceil(x)); y=f('current'); cur.append('--' if y!=y else '$%d$'%math.ceil(y)); ok((y!=y)==(float(kv(p)['s'])<=.5),'dash in Table 2')
intex('life of $\\sigma_1$: $N/L$ above&'+'&'.join(life),'Table 2, life'); intex('current in $\\sigma_1$: $N/L$ above&'+'&'.join(cur),'Table 2, current')
# Tables 3, 4, 5
film={}
for p,q in pairs('ROW',8):
    h=p.split('|')[0].split()[1:]; close(p,q,['s','p0','lnp1','lnPZ','log10t1','ratio2','log10t2']); u,v=kv(p),kv(q); m=lambda k: math.floor(min(float(u[k]),float(v[k])))
    c=(u['current'],v['current']); ok('none' in c or max(map(float,c))<0,'sign of the current'); c='none' if 'none' in c else '$%.2f$'%max(map(float,c))
    intex('$%s$&$%s$&$%s$&$%s$&$%s$&$%.1f$&$%.1f$&$10^{%d}$&%s&$%s$&$10^{%d}$'%(*h,up(-min(float(u['lnp1']),float(v['lnp1'])),1),down(-max(float(u['lnPZ']),float(v['lnPZ'])),1),m('log10t1'),c,u['ratio2'],m('log10t2')),'row of Table 3')
    if h[0]=='2': film[h[2]]=max(film.get(h[2],(0,'')),(m('log10t2'),h[3]),key=lambda z:z[0])
for p,q in pairs('FILM',4): h=p.split('|')[0].split()[1:]; close(p,q,['s','log10t2']); film[h[1]]=(math.floor(min(float(kv(z)['log10t2']) for z in (p,q))),h[2])
o=['0.01','0.02','0.03','0.04','0.05','0.07']; ok(sorted(film)==o,'columns of Table 5'); intex('$L$&'+'&'.join('$%s$'%film[x][1] for x in o),'L in Table 5'); intex('$t_2$&'+'&'.join('$10^{%d}$'%film[x][0] for x in o),'t2 in Table 5')
for p,q in pairs('CUR',7):
    h=p.split('|')[0].split()[1:]; close(p,q,['sites','p0','log10t1','upper','classical','limit']); u,v=kv(p),kv(q); lo=min(float(u['lower']),float(v['lower'])); ok(abs(float(u['lower'])-float(v['lower']))<=3e-4 and lo>0,'current bound'); ok(float(u['upper'])<=1.0001,'upper bound')
    si=float(u['sites']); e=math.floor(math.log10(si)); L=h[2] if len(h[2])<5 else format(int(h[2]),',').replace(',','\\,')
    intex('$%s$&$%s$&$%s$&$%s$&$%.1f\\cdot10^{%d}$&$%.3f$&$%.2f$&$%d$&$10^{%d}$'%(h[0],h[1],L,h[3],si/10**e,e,down(lo,3),down(float(u['limit']),2),math.floor(float(u['classical'])),math.floor(min(float(u['log10t1']),float(v['log10t1'])))),'row of Table 4')
em=pairs('EMPTY',7)
for p,q in em+pairs('NOFILM',1): ok('found=None' in p and 'found=None' in q,'a search found something: '+p+q)
for p,q in em: h=p.split('|')[0].split()[1:]; intex('('+','.join(h[1:])+')$','ring without a result')
z=[]
for p,q in pairs('CUBE',3): close(p,q,['lnn','log10L','cubed'],2e-4); z.append([down(min(float(kv(x)[k]) for x in (p,q))/1e5,1) for k in ('lnn','log10L','cubed')])
if len(z)==3: intex('asks for $\\ln n\\ge%.1f\\cdot10^5$ at $U=T=0.1J$'%z[0][0],'size of n'); intex('$L>10^{150000}$','size of the cube'); ok(z[0][1]>=1.5,'size of the cube'); intex('$L>10^{%.1f\\cdot10^5}$'%z[0][2],'cube'); intex('$10^{%.1f\\cdot10^5}$ and $10^{%.1f\\cdot10^6}$'%(z[2][1],down(z[2][2]/10,1)),'cube at U=J')
g=nums(r'GREEN difference from the pseudo-inverse (\S+) (\S+)',b,'Green function'); ok(max(g[:2])<1e-6,'Green function')
# tests
s=log('one_small'); ok(len(re.findall(r'^pass ',s,re.M))==9 and len(re.findall(r'^control refused ',s,re.M))==4,'number of tests and controls, set one')
x=nums(r'T2 free-energy inequality smallest slack/\(J t mu Gam\) (\S+)',s,'T2')[0]; c=nums(r'T2 without the thermal cost violated by (\S+)',s,'T2 control')[0]; intex('smallest slack is $%.3f\\,Jt\\mu\\Gamma_B$'%down(x,3),'T2'); intex('by up to $%.3f$ in the same units'%c,'T2 control')
x=nums(r'T3 heavy largest ln/ln bound (\S+)',s,'T3')[0]; intex('at most $%.3f$ of the bound'%x,'T3')
f=[re.search(pat+r' ratios ([\d. ]+)',s) for pat in ('T4a Hilbert-Schmidt','T4b energy in the boundary set','T4c rate')]; f=[max(map(float,m[1].split())) if m else 9 for m in f]; intex('at most $%.3f$, $%.3f$ and $%.3f$ of the bounds'%tuple(f),'T4')
s=log('one_blocks'); m=re.search(r'\(1\) largest eigenvalue[^:]*: ([\d. ]+)',s); intex('largest eigenvalue $%.2f$ of the allowed one'%(max(map(float,m[1].split())) if m else 9),'blocks'); ok(len(re.findall(r'^pass ',s,re.M))==3 and len(re.findall(r'^control refused ',s,re.M))==1,'number of tests, blocks')
s=log('two_onesite'); x=nums(r'over (\d+) potentials (\S+) .*?free rotor (\S+) ',s,'one site'); ok(x[1]>.99999,'one site'); intex('in $%s$ random potentials: $\\bE\\abs\\bu^2/b_T\\ge1.000$'%('%d'%x[0] if x[0]==x[0] else '?'),'one site'); ok(len(re.findall(r'^control refused ',s,re.M))==1,'control, one site')
s=log('two_rotors5'); ok(len(re.findall(r'^control refused ',s,re.M))==3 and len(re.findall(r' <= ',s))>=60,'controls, five rotors'); v=re.findall(r'best lower bound (\S+)',s); ok(len(v)==4 and all(float(x)<0 for x in v),'sign of the lower bound, five rotors')
s=log('two_montecarlo'); ok(len(re.findall(r'^T/J',s,re.M))==5 and len(re.findall(r'^control refused ',s,re.M))==1,'Monte Carlo')
if bad: print('\n'.join('BAD '+x for x in bad)); print('CHECK FAILED'); sys.exit(1)
print('CHECK PASSED: %d comparisons'%n)
