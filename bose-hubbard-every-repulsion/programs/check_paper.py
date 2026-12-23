# Compares the table and the quoted numbers of the paper with the logs.  usage: check_paper.py LOGFOLDER
import os,re,sys
here=os.path.dirname(os.path.abspath(__file__)); log=lambda n:open(os.path.join(sys.argv[1],n+'.log')).read(); tex=open(os.path.join(here,'..','bose-hubbard-every-repulsion.tex')).read(); ok=True
def want(name,cond):
    global ok; print(('ok     ' if cond else 'WRONG  ')+name); ok&=bool(cond)
t=tex[tex.index('\\label{tab:cert}'):]; t=t[t.index('\\midrule')+8:t.index('\\bottomrule')]; rows=[[c.strip(' $\n\\') for c in r.split('&')] for r in t.split('\\\\') if '&' in r]
A=[log(n) for n in ('A1','A2','A3')]; B=log('B')
for r in rows:
    s=r[0][0]; na=[tuple(re.search(r'scheme %s boxes after division (\d+) smallest value ([\d.]+)'%s,x).groups()) for x in A]; n=int(re.search(r'boxes %s (\d+) cover .*: True'%s,A[0]).group(1)); v=min(float(x[1]) for x in na)
    want('program A, scheme %s: %s boxes, value %s'%(s,r[2],r[3]),sum(int(x[0]) for x in na)==n==int(r[2]) and v+1e-9>=float(r[3])>=.0105)
    n=int(re.search(r'boxes %s (\d+) cover .*: True'%s,B).group(1)); v=float(re.search(r'scheme %s smallest value ([\d.]+)'%s,B).group(1)); want('program B, scheme %s: %s boxes, value %s'%(s,r[4],r[5]),n==int(r[4]) and v+1e-9>=float(r[5])>=.0105)
want('nothing refused',all('refused 0' in x for x in A+[B]))
y=[float(x) for x in re.findall(r'product state: y_0 >= ([\d.]+)',A[0]+B)]; want('product state: %s, quoted 0.2668'%y,len(y)==2 and min(y)>=.2668 and '0.2668>' in tex)
c=log('controls'); d1=[float(x) for x in re.search(r'10\^5: (.*)',c).group(1).split()]; want('one dimension: %s, quoted 0.18 and -1.75'%d1,abs(d1[0]-.18)<.02 and abs(d1[-1]+1.75)<.01)
e=log('exact'); want('exact diagonalisation: no violation','violations: 0' in e); # regions and constants of the second table
C=log('H-C'); D=''.join(log('H-'+p) for p in ('D3a','D3b','D3c','D2')); cC={t:(float(m),float(v)) for t,m,v in re.findall(r'tree (\w+) margin (\S+) : RESULT PROVED .* refused 0 constant n0>=(\S+) rho',C)}; cD={t:(float(m),float(v)) for t,m,v in re.findall(r'TREE (\w+) margin (\S+) .*refused leaves 0 roots refused 0 .*c>=(\S+)',D)}
want('programs C and D accept the same 14 trees',len(cC)==14 and set(cC)==set(cD)); want('317 root boxes, 1447 end boxes: C and D',all((sum(int(x) for x in re.findall(r'roots (\d+) leaves',z)),sum(int(x) for x in re.findall(r'leaves (\d+) (?:outside|excluded)',z)))==(317,1447) for z in (C,D)))
use={(3,'0.2,0.5'):'A0',(3,'0.5,0.7'):'A1',(3,'0.7,0.8'):'A2',(3,'0.8,0.85'):'A3',(3,'0.85,0.88'):'A4',(3,'0.88,0.915'):'B',(3,'0.915,0.92'):'B9',(3,'0.92,0.929'):'C E4 E1',(3,'0.92,1'):'C',(3,'1,1.2'):'F',(2,'0.1,0.15'):'G1',(2,'0.15,0.2'):'G1',(2,'0.2,0.5'):'G2',(2,'0.5,0.6'):'G2',(2,'0.6,0.7'):'G3',(2,'0.7,0.8'):'G3',(2,'0.8,1'):'G3'}
t=tex[tex.index('\\label{tab:regions}'):]; t=t[:t.index('\\end{table}')].split('\\begin{tabular}')[1:]; k=0; cov=log('H-cover')
for d,x in zip((3,2),t):
    x=x[x.index('\\midrule')+8:x.index('\\bottomrule')]
    for r in x.split('\\\\'):
        if '&' not in r: continue
        q=[z.strip(' $\n[]') for z in r.split('&')]; tr=use[(d,q[0])].split(); lo=min(min(cC[z][1],cD[z][1]) for z in tr); k+=1
        u=q[1].replace('$','').replace('\\le','<=').replace('\\ge','>='); us=[('0',None)] if u=='all' else [('0',z[2:]) if z.startswith('<=') else (z[2:],None) for z in u.replace(' ','').split(',')]
        cv=all(re.search(r'd %d  density \[%s\]  U from %s to %s  covered: True'%(d,re.escape(q[0]),a,b or 'infinity'),cov) for a,b in us)
        want('d=%d, density [%s], U %s: margin %s, constant %s (programs: %.6f), covered'%(d,q[0],u,q[2],q[3],lo),all(cC[z][0]==float(q[2])==cD[z][0] for z in tr) and float(q[3])<=lo<float(q[3])*1.1 and cv)
want('17 rows',k==17)
v=[float(z) for z in re.findall(r'd 3 U .*best value (-?[\d.]+)',log('H-insulator'))]; want('insulator at one particle per site: %s'%v,len(v)==5 and max(v)<0)
st=log('states'); want('trial states: 871 and 215 certified',all(re.search(r'%s: %d states used by the boxes .* refused 0 '%z,st) for z in (('d=3',871),('d=2',215))))
want('exact diagonalisation, higher densities: no violation','violations []' in log('exact-higher'))
want('all logs end with OK',all(re.search(r'^RESULT .*OK$',x,re.M) for x in A+[B,c,e]+[log('H-'+p) for p in ('C','D3a','D3b','D3c','D2','cover','controls','insulator')]+[log('exact-higher'),st]))
print('RESULT check_paper '+('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
