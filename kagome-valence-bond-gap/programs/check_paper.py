# Compares the outputs of the programs with each other and with every number of the paper that comes from them.
# usage: python3 check_paper.py [LOGDIR] [control]    exit status 0 only if everything agrees; with "control" one number of the paper is changed and the comparison must fail
import math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); logs=sys.argv[1] if len(sys.argv)>1 else os.path.join(here,'logs')
tex=open(os.path.join(here,'..','kagome-valence-bond-gap.tex'),encoding='utf-8').read(); bad=[]; n=0
if sys.argv[2:]==['control']: assert tex.count('q:=R_b\\,g\'(R_b)\\le0.741')==1; tex=tex.replace('q:=R_b\\,g\'(R_b)\\le0.741','q:=R_b\\,g\'(R_b)\\le0.740')
def ok(c,what):
    global n; n+=1
    if not c: bad.append(what)
def text(t,what): ok(t in tex,'the paper does not contain %s: %s'%(what,t))
def read(name,result='RESULT'):
    s=open(os.path.join(logs,name+'.log'),encoding='utf-8').read(); ok(result in s and not re.search(r'Traceback|FAIL|Warning|\bnan\b|bound respected: False',s),'not passed: '+name); return s
f=lambda p,s,k=1: float(re.search(p,s)[k])
# counts
a=read('count_one','c 31'); b=read('count_two','RESULT count OK'); ca,cb=[{(m[1],int(m[2])):int(m[3]) for m in re.finditer(r'^([cN]) (\d+) (\d+)',s,re.M)} for s in (a,b)]
for k in [('c',i) for i in range(1,31)]+[('N',L) for L in range(6,31,2)]: ok(ca[k]==cb[k],'counts differ %s %d'%k)
text('&'.join(str(ca['N',L]) for L in range(6,31,2))+r'\\','N_L'); text('$c_{30}=%d$'%ca['c',30],'c_30')
ns={int(m[1]):int(m[2]) for m in re.finditer(r'^N (\d+) \d+ nstar (\d+)',b,re.M)}; text('$n(L)$&'+'&'.join(str(ns[L]) if ns[L] else '' for L in range(6,27,2)),'n(L)'); ok(all(ns[L]<=4*L for L in ns),'4L')
# the four conditions
e=read('conditions_exact','all four conditions hold: OK'); i=read('conditions_interval','all conditions at tau = 1/2 hold: OK')
v=dict(s=(f(r's\(R0\) = (\S+)',e),f(r's\(4/3\) = (\S+)',i)),g=(f(r'G <= ([\d.]+),',e),f(r'G (\S+) q',i)),q=(f(r'q = (\S+)',e),f(r' q (\S+)',i)),A=(f(r'A <= ([\d.]+),',e),f(r'A (\S+) e',i)),e=(f(r', e = (\S+)',e),f(r' e (\S+)',i)),t=(f(r'R0/sqrt2 = (\S+)',e),f(r'\(0\) (\S+)',i)))
for key,pat in (('s',r's\(\\frac43\)\\le([\d.]+)\$;'),('g',r'g\(R_b\)\\le([\d.]+)\$'),('q',r"q:=R_b\\,g'\(R_b\)\\le([\d.]+)\$"),('A',r'there is \$A\\le([\d.]+)\$'),('e',r'is at most \$([\d.]+)\$\.'),('t',r'R_0\\le([\d.]+)\$, and')):
    m=re.search(pat,tex); ok(m is not None and max(v[key])<=float(m[1]) and float(m[1])-max(v[key])<2e-3,'condition '+key)
ok(f(r'R_\* <= (\S+)',e)<=1.01406 and f(r'R_b = (\S+)',e)<=1.0146,'R_b'); text('z\\in[1.01406,\\frac43]','interval'); text('$R_b=1.0146$','R_b')
text('$s(\\frac43)\\le%.4f$, $q\\le%.4f$, $\\epsilon\\le%.4f$'%(v['s'][0],v['q'][0],v['e'][0]),'exact values'); text('gives $%.4f$, $%.4f$, $%.4f$'%(v['s'][1],v['q'][1],v['e'][1]),'interval values')
# small overlaps
s=read('small_overlap_exact','RESULT small_overlap_exact OK'); G={'1/%s'%m[1]:float(m[2]) for m in re.finditer(r'tau 1/(\d+)[^\n]*?gap >= (\S+)',s)}
down=lambda x,k: math.floor(x*10**k)/10**k
row=[down(G[k],3) for k in ('1/9','1/10','1/12','1/16','1/32','1/64')]; text('&'.join('$%.3f$'%x for x in row),'table of gaps')
m=re.search(r'm 4 tau 1/16  eps star (\S+), B (\S+), A (\S+), pair (\S+), leg pair (\S+) \| c1 <= (\S+)  c2 <= (\S+)',s); w=[float(x) for x in m.groups()]
t=[float(x) for x in re.search(r'\$\\eps\\le\$&(.*?)\\\\',tex)[1].replace('$','').split('&')]; ok(len(t)==7 and all(x<y<x+2e-4 for x,y in zip(w,t)),'table of eps')
r=(1+2**-7)/(1-2**-7); text('this is $%.3f$ for $m=7$'%(r**-12*(1-6*(r**5-1)*r**7-6*(r-1)*r**11)),'earlier estimate'); r=(1+2**-6)/(1-2**-6); ok(1-6*(r**5-1)*r**7-6*(r-1)*r**11<0,'m=6')
near=read('small_overlap_numeric_near','RESULT near done'); leg=read('small_overlap_numeric_leg','RESULT leg done'); c1={m[1]:float(m[2]) for m in re.finditer(r'near tau (\S+) c1 (\S+)',near)}; c2={m[1]:float(m[2]) for m in re.finditer(r'leg tau (\S+) c2 (\S+)',leg)}
ok(c1['1/16']<=w[5] and c2['1/16']<=w[6],'angles below the bounds'); text('they are $%.4f$ (common edge) and $%.4f$ (joined by an edge)'%(c1['1/16'],c2['1/16']),'angles 1/16')
text('they are $%.3f$ and $%.3f$. So the gap of $P_f+P_g$ is $%.3f$ and $%.3f$'%(c1['1/2'],c2['1/2'],1-c1['1/2'],1-c2['1/2']),'angles 1/2')
# pattern
k=read('kagome_pattern','RESULT kagome_pattern OK'); C=dict(re.findall(r': (\d+) sites, \d+ cells of nine; coverings (\d+)',k)); ok(C=={'27':'0','54':'128','108':'8192'},'coverings'); text('$128$ for $54$ sites and $8192$ for $108$ sites; the last ones form four classes of $2048$','coverings')
ok('[2048, 2048, 2048, 2048]' in k and f(r'largest difference (\S+)',k)<1e-12,'classes'); text('smallest eigenvalue $%.3f$'%f(r'smallest eigenvalue (\d\.\d+)',k),'eigenvalue')
P=re.findall(r': (\d+) sites per cell, chains of (\d+), frozen pairs per cell (\d+)\.0.*True',k); ok(len(P)==2,'patterns'); text('cells of $%s$ sites (chains of $%s$ sites, $%s$ frozen singlets) and of $%s$ sites (chains of $%s$, $%s$ frozen singlets)'%(P[0]+P[1]),'patterns')
# lemmas
l=read('lemma_tests','RESULT lemma_tests OK'); R=[tuple(map(float,m)) for m in re.findall(r'tau 0\.5, labels \d+: closing ratios in \[(\S+), (\S+)\].*?loops (\S+), paths (\S+)',l)]; ok(len(R)==5,'five sectors')
text('lie between $%.3f$ and $%.3f$'%(min(x[0] for x in R),math.ceil(1000*max(x[1] for x in R))/1000),'closing ratios'); ok(max(x[2] for x in R)==1,'loops reach the bound'); text('paths reach $%.3f$ of it'%max(x[3] for x in R),'paths')
ok('cluster rank tests: 62 failures 0' in l and 'rank 1 against 6' in l,'clusters'); text('for $62$ clusters','clusters')
c=read('column_test','RESULT column_test OK'); D=[float(x) for x in re.findall(r'whole column: .*?defect (\S+);',c)]; H=[float(x) for x in re.findall(r'control: .*?defect (\S+);',c)]; ok(len(D)==4 and max(D)<1e-14 and min(H)>1,'column')
# correlations
q=read('correlation_tests','RESULT correlation_tests OK'); y=read('cylinder_correlations','RESULT cylinder_correlations OK'); T={(m[1],int(m[2])):[float(x) for x in m.groups()[2:]] for m in re.finditer(r'^([KH]) distance (-?\d+): one class (\S+)  any ground state (\S+)  any superposition (\S+)',q,re.M)}
for d in range(4):
    z=['$%.5f$'%x if x>1e-6 else '$<10^{-6}$' for x in T['K',d]]+(['$%.5f$'%x for x in T['H',d]] if d<3 else ['--']*3); text('$%d$&'%d+'&'.join(z)+r'\\','correlations d=%d'%d)
ok('spin at p, r, q: equal arrows a: 1 0 0 ; equal arrows b: 0 0 1 ; different arrows: 0.5 -0.5 0.5' in q,'three spins')
ra,rb=[{m[1]:float(m[2]) for m in re.finditer(r'^REF (\d+ \d+) (\S+)',s,re.M)} for s in (q,y)]; ok(len(ra)==8 and ra.keys()==rb.keys() and all(abs(ra[k]-rb[k])<1e-15 for k in ra),'the two programs differ on the torus')
z=y.split('n=4 ')[1]; w=[x.split(':')[1] for x in re.search(r'sectors: (.*)',z)[1].split()][1:9]
for x in w: g,h=x.split('e'); text('%s\\cdot10^{%d}'%(g,int(h)),'cylinder')
S=re.findall(r'spread (\S+), values (\S+)',y); ok(len(S)==3 and abs(float(S[2][1])+.1876)<1e-4,'bond')
text(', '.join('$%.1f\\cdot10^{%d}$'%(float(x.split('e')[0]),int(x.split('e')[1])) for x,_ in S[:2])+' and $%.1f\\cdot10^{%d}$'%(float(S[2][0].split('e')[0]),int(S[2][0].split('e')[1])),'sectors')
ok(81/8*(8/9)**23<.75<81/8*(8/9)**22,'d=23')
for x in bad[:20]: print('DIFFERENT:',x)
print('comparisons',n,'differences',len(bad)); print('RESULT','PASS' if not bad else 'FAIL'); sys.exit(bool(bad))
