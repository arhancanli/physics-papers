# Reads the logs of all programs, checks every test and every control, and compares the numbers in the paper with the logs.
# usage: python3 check_paper.py LOGDIR [control]     exit status 0 only if everything agrees; with "control" one number of the paper is changed and the check must fail
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','winding-bosons.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: tex=tex.replace('$10^{37}$','$10^{38}$')
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def log(name):
    p=os.path.join(logs,name+'.log')
    if not os.path.exists(p): bad.append('missing log '+name); return ''
    s=open(p,encoding='utf-8').read(); ok('RESULT PASS' in s and not re.search(r'Traceback|FAIL',s),'not passed: '+name); return s
def num(pat,s,what,g=1):
    m=re.search(pat,s)
    if not m: bad.append('not found: '+what); return float('nan')
    return float(m.group(g))
def intex(t,what): ok(t in tex,'the paper does not contain %s: %s'%(what,t))
cut=lambda x,k: '%.*f'%(k,math.floor(x*10**k+1e-9)/10**k)
a,b=log('constants_one'),log('constants_two')
kv=lambda s:[dict(re.findall(r'(\S+?)=([-+\de.,]+)',l)) for l in s.splitlines() if l.startswith('ROW')]
ra,rb=kv(a),kv(b); ok(len(ra)==len(rb)==7,'seven rows')
for u,v in zip(ra,rb):
    ok(all(u[k]==v[k] for k in ('L','N','nu','l','m')) and abs(float(u['log10r'])/float(v['log10r'])-1)<1e-3,'the programs differ in row %s'%u); ok(max(float(u['twist']),float(v['twist']))<.01,'twist')
    life=math.floor(min(float(u['log10life']),float(v['log10life']))); L,N=int(u['L']),int(u['N'])
    intex('$%d$&$%d$&$%d$&$%s$&$%s$&$10^{%d}$\\\\'%(L,N,N//L,u['l'],cut(float(u['window']),1),life),'row %d %d'%(L,N))
# theorem
par=[l.split() for l in open(os.path.join(here,'parameters.txt')) if l.startswith(('THEOREM','TWIST'))]
for nm,v in zip((r'\alpha_1',r'\beta_1',r'\rho',r'\alpha_2',r'\beta_2','k_1','k_2','r_0'),par[0][1:9]): intex('%s=%s'%(nm,v),'parameter')
intex(r'$\alpha_1=%s$, $\beta_1=%s$, $k_1=%s$ and $\rho_s=%s$'%tuple(par[1][1:5]),'parameters of the twist')
x=max(num(r'ln N=50: ln r <= (\S+?),',a,'rate one'),num(r'ln N=50: ln r <= (\S+?),',b,'rate two')); intex(r'\ln r_*\le-185.5$','rate'); ok(x<=-185.5,'rate %g'%x)
for s in (a,b): ok(num(r'P\(w != k\) <= (\S+?)[, ]',s,'twist')<=3.2e-4,'twist probability')
intex(r'at most $3.2\cdot10^{-4}$','twist probability'); ok(min(float(z) for z in re.findall(r'modulus\^2 >= ([\d.]+)',a+b))>=.12,'modulus'); intex(r'r_i^2\ge0.12','modulus')
ma=re.search(r'all L>=1000: m >= (\S+), with phases \(1 per cent\) >= (\S+);',a); mb=re.search(r'L>=1000: m >= (\S+), with phases >= (\S+)',b)
if ma and mb:
    intex('The result is $%s$ for $\\vs=0$ and $%s$ for $\\vs=0.01$'%(cut(float(ma[1]),4),cut(float(ma[2]),4)),'m one'); intex('finds $%s$ and $%s$'%(cut(float(mb[1]),4),cut(float(mb[2]),4)),'m two')
else: bad.append('m not found')
ok(num(r'lattice sum <= (\S+),',a,'S')<19.2,'lattice sum'); intex('below $19.2$','lattice sum'); ok(num(r'slab (\S+) L',a,'exponent')/2>=2.5e-4 and num(r'pair (\S+) L',a,'exponent')/2>=2.5e-4,'exponents')
rho,b1,r0,b2=[float(par[0][i]) for i in (3,2,8,5)]; t=(2*rho-4*r0)*math.cos(math.pi/32)-b2; ok(min(.399*r0**2/8,.399*(b1-rho**2-1e-8)**2/16,.399*t*t/8)>=2.6e-7,'exponents of the coherent states')
ok(abs(num(r'W_3 = (\S+)',a,'W')-.252731)<1e-7 and .252731<=num(r'W_3 <= (\S+)',b,'W')<=.2529,'W_3'); intex('W_3=0.252731$','W_3'); ok(abs(num(r'limit of m for d=3: (\S+)',a,'limit')-.24647)<2e-5,'limit of m'); intex('this is $0.2464$','limit of m')
i2=max(num(r'I_2\+ <= (\S+)',s,'I2') for s in (a,b)); i3=max(num(r'I_3\+ <= (\S+)',s,'I3') for s in (a,b)); ok(i2<=.244631 and i3<=.11486 and .5-2*i2>=.010738 and 2*.010738*6*math.pi**2/(15+2*math.pi**2)>.0366 and .5-math.sqrt(6)*i3>=.2186,'I_d'); intex(r'$I_2^+\le0.244631$, $s_0\ge0.010738$','I_2'); intex(r'$I_3^+\le0.11486$, $s_0\ge0.2186$','I_3')
lim={m[0]:(float(m[1]),int(m[2])) for m in re.findall(r'LIMIT (.*?): .*?below (\S+) .*?>= (\d+)',a)}; ok(lim['d=2 collective'][0]>.0366 and lim['d=3 collective'][0]>.745,'windows'); intex('above $0.0366$ for $d=2$ and above $0.745$ for $d=3$','windows')
intex(r'is $N/L\ge%d\,k^2$ for $d=3$ and $%d\,k^2$ for $d=2$'%(lim['d=3 collective'][1],lim['d=2 collective'][1]),'limits of the method')
for s in (a,b): z=[float(q) for q in re.findall(r'PLANE.*?log10 r = (\S+)',s)]; ok(len(z)==2 and max(z)<-5,'plane')
m1=[float(u['m']) for u in ra]; intex('$%.4f$ for $L=1000$, $l=446$, and $%.4f$ for $L=300$, $l=133$'%(m1[5],m1[1]),'m of single rings')
for t_ in ('0.707\\ge9\\pi/40','0.0283\\ge9\\pi/1000'): intex(t_,'windows')
ok(.707>=9*math.pi/40 and .0283>=9*math.pi/1000 and .2828>=9*math.pi/100 and 4.4*4*math.pi/.2828<196 and 4.4*4*math.pi/.0283<2000 and 4.4*4*math.pi/.707<80,'constants of part (c)')
# tests
s=log('one_operators'); m=re.findall(r'smallest eigenvalue (\S+); control without the cost of the measurement (\S+)',s); ok(len(m)==4,'operators')
if m: p,q=min(float(z[0]) for z in m),min(float(z[1]) for z in m); ok(p>0>q,'operator inequality or control'); intex('is $%.4f$ or more; without the cost of the measurement it is $%.4f$'%(p,q),'operators')
ok(abs(num(r'norm Z=(\S+)',s,'Z')-3)<1e-9,'Z'); x=num(r'bound: largest (\S+);',s,'commutator'); ok(x<=1<num(r'quarter of the bound: (\S+)',s,'commutator control'),'commutator'); intex('at most $%.3f$ of the bound'%x,'commutator')
s=log('one_polygon'); m=re.search(r'good points (\d+), .*?: (\d+); control .*?: (\d+)',s); k=re.search(r'polygons (\d+): winding changed (\d+), modulus bound violated (\d+); .*?changed (\d+)',s)
ok(m and k and m[2]==k[2]==k[3]=='0' and int(m[3])>0 and int(k[4])>0,'polygons or controls')
if m and k: intex('$%s$ random good points, and merging for $%s$ random polygons'%(m[1],k[1]),'polygons')
s=log('two_coherent'); m=re.search(r'tests (\d+); .*? (\S+), control exponent 1/2: (\S+); overlap: (\S+), control exponent 1/6: (\S+)',s); ok(m and float(m[2])<=1e-6 and float(m[4])<=1e-6 and float(m[3])>0 and float(m[5])>0,'coherent states or controls')
if m: intex('$%s$ random pairs'%m[1],'pairs')
s=log('two_ring'); m=re.search(r'(\d+) low states .*?at least (\S+), control .*? (\S+); tail .*?at most (\S+), control .*? (\S+)$',s,re.M); ok(m and float(m[2])>=0>float(m[3]) and float(m[4])<=0<float(m[5]),'tail or controls')
if m: intex('$%s$ lowest states'%m[1],'low states')
m=re.findall(r'smallest eigenvalue (\S+); controls: no cost of the measurement (\S+), gain x 4 (\S+)',s); ok(len(m)==3,'collective')
if m: v=[min(float(z[i]) for z in m) for i in range(3)]; ok(v[0]>0>max(v[1],v[2]),'collective or controls'); intex('is $%.4f$ or more; without the cost of the measurement it is $%.4f$, with a gain four times as large $%.4f$'%tuple(v),'collective')
print('%d checks'%n); print('RESULT PASS' if not bad else 'RESULT FAIL\n'+'\n'.join(bad)); sys.exit(1 if bad else 0)
