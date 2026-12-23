"""Compares the numbers printed in the paper with the logs.  usage: python3 check_paper.py LOGDIR PAPER.tex"""
import glob,json,math,os,re,sys
D,X=sys.argv[1:3]; tex=open(X).read(); J=json.load(open(D+'/results/tables.json')); bad=[]
num=lambda s:[float(x) for x in re.findall(r'[-+]?\d+(?:\.\d+)?',s.replace('$','').replace(r'\,',''))]
def tab(label):
    i=tex.index('label{tab:%s}'%label); b=tex[i:tex.index(r'\end{tabular}',i)]; return [num(l) for l in b.split(r'\midrule')[1].split(r'\bottomrule')[0].split(r'\\') if num(l)]
def cmp(name,a,b,tol=1e-9):
    if len(a)!=len(b) or any(abs(x-y)>tol for x,y in zip(a,b)): bad.append((name,a,b))
R=tab('main'); 
if len(R)!=len(J['table']): bad.append(('main','rows',len(R)))
for r,o in zip(R,J['table']): cmp('main',r,[o[0],o[1],o[2],float(o[3].split()[-1]),o[4],o[5],o[6]])
S=[r for q in tab('small') for r in ([q[:4],q[4:]] if len(q)>4 else [q])]; S.sort()
if len(S)!=len(J['small']): bad.append(('small','rows',len(S)))
for r,o in zip(S,J['small']): cmp('small',r,[o[0],o[1],o[3],o[4]])
C=tab('charge')
for r,o in zip(C,J['charge']): cmp('charge',r,o)
T=sorted(r for q in tab('trials') for r in (q[:5],q[5:])); W=sorted([float(k.split()[-1])]+[v[0],v[1],v[2],v[3]] for k,v in J['trials'].items())
if len(T)!=14: bad.append(('trials','rows',len(T)))
for r,o in zip(T,W): cmp('trials',r[:4],o[:4],1e-10); cmp('trials',r[4:],o[4:],5.1e-3)
i=tex.index('$U-L\\le$'); a,b=[num(re.sub(r'\\%','',l.split('&',1)[1])) for l in tex[i:].split(r'\\')[:2]]
for x,y,k in zip(a,b,('0.2325-0.36','0.36-0.74','0.74-0.78','0.78-0.8')):
    d,r=J['claims'][k]
    if not (d<=x<=d+2e-4 and r<=y<=r+.11): bad.append(('theorem',k,x,y,d,r))
q=next(o for o in J['charge'] if o[0]==.6); ctl=open(D+'/controls.log').read(); r6=next(o for o in J['table'] if o[0]==.6); r24=next(o for o in J['table'] if o[0]==.24); s10=next(o for o in J['small'] if o[0]==.1)
txt=[(r'$%.6f\le q(m)\le%.6f$, while our lattice has $q=%.6f$'%(q[2],q[3],q[4]),1),('($%.4f$ against $%.4f$ at $h=0.24$)'%(r24[2]-r24[1],r24[6]-r24[2]),1),('$L\\ge%.4f$ and our lattice has energy at most $%.4f$'%(math.floor(r6[1]*1e4)/1e4,math.ceil(r6[2]*1e4)/1e4),1),('leaves less than $%.1f\\%%$'%(math.ceil(s10[4]*10-1e-9)/10),1),('%.6f'%J['claims']['margin'],1),('%.6f'%J['claims']['U08'],2)]
txt+=[(x,1) for x in re.search(r'h = 0.1: best trial energy (\S+), above the spiral, whose energy is at most (\S+)',ctl).groups()]+[(re.search(r'h = 0.81: best trial energy \+(\S+),',ctl).group(1),1)]
for s,k in txt:
    if re.sub(r'\s+',' ',tex).count(s)<k: bad.append(('text',s,tex.count(s),k))
L=sorted(glob.glob(D+'/*.log')); L=[f for f in L if os.path.basename(f)!='paper.log']
for f in L:
    if not re.match(r'RESULT .*OK$',open(f).read().strip().split('\n')[-1]): bad.append(('log',f))
cert=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.json'))); g=sorted(float(o['h']) for o in cert if o['ell']=='0'); w=sorted([r[0] for r in R]+[r[0] for r in S]+[.802])
if [x for x in g if x not in w] or [x for x in w if x not in g]: bad.append(('fields',[x for x in g if x not in w],[x for x in w if x not in g]))
print('rows compared: %d, %d, %d, %d; logs: %d'%(len(R),len(S),len(C),len(T),len(L))); [print('MISMATCH',b) for b in bad]; print('RESULT check_paper','OK' if not bad else 'FAIL')
