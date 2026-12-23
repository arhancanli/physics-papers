# Compares the two tables and the quoted numbers of the paper with the logs.  usage: check_paper.py LOGFOLDER
import os,re,sys
here=os.path.dirname(os.path.abspath(__file__)); log=lambda n:open(os.path.join(sys.argv[1],n+'.log')).read(); tex=open(os.path.join(here,'..','xy-order-in-field.tex')).read(); ok=True
def want(name,cond):
    global ok; print(('ok     ' if cond else 'WRONG  ')+name); ok&=bool(cond)
def table(label): t=tex[tex.index('\\label{tab:%s}'%label):]; t=t[t.index('\\midrule')+8:t.index('\\bottomrule')]; return [[c.strip(' $\n\\') for c in r.split('&')] for r in t.split('\\\\') if '&' in r]
fl=lambda s:eval(s,{}) 
A=re.findall(r'^d=(\d) S>=(\S+) s=(\S+) theta=(\S+) f<=(\S+): PROVED, (\d+) boxes, area covered, smallest L-R >= (\S+)',log('A'),re.M); B=re.findall(r'^d=(\d) S>=(\S+) s=(\S+) theta=(\S+) f<=(\S+): PROVED, (\d+) boxes, area covered, smallest L-R >= (\S+)',log('B'),re.M)
for r in table('const'):
    key=[fl(x) for x in r[:5]]; f=lambda X:[(int(x[5]),float(x[6])) for x in X if all(abs(fl(u)-v)<1e-12 for u,v in zip(x[:5],key))]
    for nm,X,n,mg in (('A',A,r[5],r[6]),('B',B,r[7],r[8])): h=f(X); want('certificate 2, program %s, row %s: %s boxes, margin %s'%(nm,' '.join(r[:5]),n,mg),len(h)==1 and h[0][0]==int(n) and h[0][1]+1e-9>=float(mg))
if 'label{tab:all}' in tex:
    P=r'^\S+: d=(\d) S>?=(\S+) theta=(\S+): n_0 >= (\S+) \(S\^2-m\^2\) PROVED, (\d+) boxes, area covered True \(with one box removed: False\), smallest certified ratio ([\d.]+)'
    A,B=[re.findall(P,log(n),re.M) for n in ('A-all','B-all')]
    for r in table('all'):
        key=[fl(x) for x in r[:4]]; f=lambda X:[(int(x[4]),float(x[5])) for x in X if all(abs(fl(u)-v)<1e-12 for u,v in zip(x[:4],key))]
        for nm,X,n,mg in (('A',A,r[4],r[5]),('B',B,r[6],r[7])): h=f(X); want('certificate 1, program %s, row %s: %s boxes, ratio %s'%(nm,' '.join(r[:4]),n,mg),len(h)==1 and h[0][0]==int(n) and h[0][1]+1e-9>=float(mg)>key[3])
m=[float(x) for n in ('A','B') for x in re.findall(r'^star: .*\|m\| >= (\S+) at',log(n),re.M)]; want('star bound 0.2531 in both programs',len(m)==2 and min(m)>=.2531)
c=re.findall(r'^control, (.*?): at f=1(?:\.0)?, y=0(?:\.0)? the best.*? (-?\d\.\d+)$',log('A-controls')+log('B-controls'),re.M); v=lambda k:[float(x) for n,x in c if k in n]
want('control values -0.13, -0.27, -0.27: %s'%c,len(v('raised'))==2 and all(abs(x+.13)<.006 for x in v('raised')) and all(abs(x+.27)<.006 for x in v('d=2 with S=1')+v('half filling')) and len(v('d=2 with S=1')+v('half filling'))==4)
e=log('exact'); g=lambda k:max(float(x) for x in re.findall(k+r' ([\d.]+)',e)); want('exact diagonalisation: largest ratios %.3f, %.3f, %.4f; star %s'%(g('twist with condensate'),g('uniform twist'),g('convexity step'),re.findall(r'and ([\d.]+) with the coupling',e)),max(g('twist with condensate'),g('uniform twist'),g('convexity step'))<1)
want('all logs end with OK',all(re.search(r'^RESULT .* OK$',log(n),re.M) for n in ('A','A-controls','A-all','B','B-controls','B-all','exact','exact2')))
x=log('exact2'); want('version 2: strict convexity for spin 1/2, 1, 3/2, components of the fold, removed sites, electrons','violations 0;' in x and len(re.findall(r'part 1: .*smallest E\(N\+1\)\+E\(N-1\)-2E\(N\) = 0\.\d+; slopes',x))==5)
print('RESULT check_paper '+('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
