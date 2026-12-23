# Compares the table, the figure and the quoted numbers of the paper with rows.json and the logs.  usage: check_paper.py LOGFOLDER
import json, math, os, re, sys
here=os.path.dirname(os.path.abspath(__file__)); log=lambda n: open(os.path.join(sys.argv[1],n+'.log')).read(); tex=open(os.path.join(here,'..','interacting-kitaev-chain.tex')).read(); ok=True
def want(name,cond):
    global ok; ok&=bool(cond); print(('ok     ' if cond else 'WRONG  ')+name)
rows=json.load(open(os.path.join(here,'rows.json'))); t=tex[tex.index('\\midrule')+8:tex.index('\\bottomrule')]; T=[[c.strip(' $\n') for c in r.replace('\\midrule','').split('&')] for r in t.split('\\\\') if '&' in r]
want('table: %d rows equal rows.json'%len(T),len(T)==len(rows)==23 and all(abs(float(a[0])-4*float(b[0]))<1e-9 and all(float(x)==float(y) for x,y in zip(a[1:],b[1:])) for a,b in zip(T,rows)))
P=r'^N=17 g=(\S+) lam=(\S+) m=(\S+) phi <= (\S+) CERTIFIED'; A,B=[{(float(g),float(l),float(m)):float(f) for g,l,m,f in re.findall(P,log(n),re.M)} for n in ('cluster-a','cluster-b')]; K=[(float(r[1]),float(r[0]),float(r[2]),float(r[3])) for r in rows]
want('Certificate 1: both programs certify phi_0 <= phi and phi_m < 1 in every row',all(X[g,l,0.]<=p and X[g,l,m]<1 for g,l,m,p in K for X in (A,B)))
d=max(abs(A[k]-B[k]) for k in A); mx=max(max(X[g,l,m] for g,l,m,p in K) for X in (A,B)); want('largest difference of the two bounds %.1e <= 1e-5, largest phi_m %.6f <= 0.99378'%(d,mx),set(A)==set(B) and d<=1.01e-5 and mx<=.99378)
want('width of the energy interval <= 1e-11',max(float(x) for x in re.findall(r'interval (\S+),',log('cluster-b')))<=1e-11)
o,i=rows[:13],rows[13:]; rg=lambda R,k:(min(r[k] for r in R),max(r[k] for r in R)); want('ranges L_0 %s %s, l_0 %s %s'%(rg(o,5),rg(i,5),rg(o,6),rg(i,6)),(rg(o,5),rg(i,5),rg(o,6),rg(i,6))==((68,165),(9,17),(133,364),(14,47)) and all('between $%d$ and $%d$'%x in tex for x in ((68,165),(9,17),(133,364),(14,47))))
r={(x[0],x[1]):x for x in rows}; want('examples of the first page',float(r['0.250','0.485'][2])>=.05 and 2*.485>=.97 and float(r['0.250','0.240'][2])>=.86 and 2*.24>=.48)
for n in ('region-a','region-b'):
    q=re.findall(r'(\d+) boxes, all conditions hold True, area covered True, smallest gap (\S+); on g<=1/4, lam<=1/8: (\S+)',log(n)); want('Certificate 2, %s: %s'%(n,q),len(q)==2 and q[0][0]=='538' and q[1][0]=='281' and float(q[0][1])>=.0306 and float(q[0][2])>=.582 and float(q[1][1])>=.0724 and float(q[1][1])/2>=.036)
want('controls',log('controls').count('ok ')==6 and all(log(n).count('REFUSED')==2 and 'area covered False' in log(n) for n in ('region-a-controls','region-b-controls')))
e=log('exact'); q=re.findall(r'\|mu\|/2t=0.485 U/t=[+-]1: \S+ (\S+) ',e); c=re.search(r'commutator with H from (\S+) to (\S+) ',e); want('edge operator, 11 sites: errors %s, commutator %s'%(q,c.groups()),float(q[0])<=.006 and float(q[1])<=.135 and 1.9<=float(c[1]) and float(c[2])<=9 and 'WRONG' not in e)
f=re.findall(r'^U/t=(\S+) .*sizes 10/12 (\S+),',log('figure_data'),re.M); want('figure: %d numerical points'%len(f),len(f)==16 and all('(%s,%s)'%(('%.4f'%float(a)).rstrip('0').rstrip('.'),('%.4f'%float(b)).rstrip('0').rstrip('.')) in tex for a,b in f))
g=dict((float(a),float(b)) for a,b in f); g1=re.search(r'^U/t=-1.2 .*10/12 (\S+),',log('figure_data'),re.M); want('share of the critical value at U=-2t: %.3f'%(.19/g[-2.]),abs(.19/g[-2.]-.64)<.01)
want('all logs end with OK',all(re.search(r'^RESULT .*OK$',log(n).strip().split('\n')[-1]) for n in ('cluster-a','cluster-b','region-a','region-a-controls','region-b','region-b-controls','lengths-a','lengths-b','controls','exact','figure_data')))
print('RESULT check_paper '+('OK' if ok else 'FAIL')); sys.exit(not ok)
