# Compares the tables and the quoted numbers of the paper with the logs.  usage: python check_paper.py LOGFOLDER
import os,re,sys
here=os.path.dirname(os.path.abspath(__file__)); log=lambda n:open(os.path.join(sys.argv[1],n+'.log')).read(); tex=open(os.path.join(here,'..','dipolar-xy-order.tex')).read(); ok=True
def want(name,cond):
    global ok; print(('ok     ' if cond else 'WRONG  ')+name); ok&=bool(cond)
def table(label): t=tex[tex.index('\\label{tab:%s}'%label):]; t=t[t.index('\\midrule')+8:t.index('\\bottomrule')]; return [[c.strip(' $\n\\') for c in r.split('&')] for r in t.split('\\\\') if '&' in r]
num=lambda s:float(s.replace('\\cdot10^{','e').rstrip('}')) if 'cdot' in s else float(s)
names=('sq','tri','fcc','bcc'); A,B=log('A-plane')+log('A-space'),log('B-plane')+log('B-space')
P=r'^%s %s: T<=(\S+) f\^.*?: n_0 >= (\S+) rho\(1-rho\) PROVED, (\d+) boxes, (?:region|area) covered True.*?, smallest margin (\S+); all r<=(\S+) at once: margin (\S+) with c'
for nm,r in zip(names,table('cert')):
    a=re.search(P%('A',nm),A,re.M).groups(); b=re.search(P%('B',nm),B,re.M).groups()
    want('certificates, %s: theta %s, s %s, %s and %s boxes, margins %s and %s'%(nm,r[1],r[2],r[3],r[5],r[4],r[6]),float(a[0])==float(b[0])==num(r[1]) and float(a[1])==float(b[1])==num(r[2]) and a[2]==r[3] and b[2]==r[5] and num(r[4])<=float(a[3])<1.2*num(r[4]) and num(r[6])<=float(b[3])<1.2*num(r[6]))
    want('small density, %s: r_0 %s, margins %s and %s'%(nm,r[7],r[8],r[9]),float(a[4])==float(b[4])==num(r[7]) and 0<=float(a[5])-num(r[8])<.0015 and 0<=float(b[5])-num(r[9])<.0015)
want('one box removed: coverage fails in all four cases of program A',len(re.findall(r'with one box removed: False',A))==4)
want('tau/(z r)<=0.07, omega<=1.35',max(float(x) for x in re.findall(r'tau/\(z r\) <= ([\d.]+)',A+B))<=.07 and max(float(x) for x in re.findall(r'omega <= ([\d.]+)',A+B))<=1.35)
z=re.findall(r'z=\[([\d.]+)',B); want('z = %s, %s'%tuple(z[:2]),z[0].startswith('9.03362') and z[1].startswith('11.03417'))
R=log('reach')
for i,r in enumerate(table('reach')):
    for j,nm in enumerate(names):
        a,b=[float(x) for x in re.search(r'reach %s: density %.2f, T proved (\S+), T of the criterion (\S+)'%(nm,num(r[0])),R).groups()]; want('table of temperatures, %s, density %s: %s, %s'%(nm,r[0],r[1+2*j],r[2+2*j]),0<=a-num(r[1+2*j])<.0011 and 0<=b-num(r[2+2*j])<.011)
rp=re.search(r'order up to T=(\S+); at T=0.4 the constant is (\S+)',R).groups(); want('reflection positivity: %s, %s'%rp,abs(float(rp[0])-2.33)<.02 and rp[1]=='0.60' and '(0.5,2.33)' in tex)
fig=[re.search(r'reach sq: density %s, .* (\S+)$'%d,R,re.M).group(1) for d in ('0.50','0.25','0.05','0.01')]; want('points of the figure: '+' '.join(fig),all('(%s,%s)'%(d,v) in tex for d,v in zip(('0.5','0.25','0.05','0.01'),fig)))
e=dict(re.findall(r'(zz two-sided|double commutator|twist with condensate|convexity step) ([\d.]+)',[l for l in log('exact').split('\n') if l.startswith('largest')][0])); want('exact diagonalisation: %s'%e,abs(float(e['zz two-sided'])-.998)<.0006 and abs(float(e['double commutator'])-.9994)<1e-4 and abs(float(e['twist with condensate'])-.9999)<1e-4 and abs(float(e['convexity step'])-.93)<.005)
want('all logs end with OK',all(re.search(r'^RESULT .*OK$',log(n),re.M) for n in ('A-plane','A-space','B-plane','B-space','controls','raw','exact','reach')))
print('RESULT check_paper '+('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
