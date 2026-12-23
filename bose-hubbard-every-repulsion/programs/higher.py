# Drives programs C and D for Proposition "certificate for higher densities".
# usage: higher.py C | D3a | D3b | D3c | D2 | cover | controls | insulator        (WORK: folder for the bins and the accepted boxes of program D; the D parts must run before `cover` and `controls`)
import sys,os,subprocess,json,re
from fractions import Fraction as Fr
H=os.path.dirname(os.path.abspath(__file__)); W=os.environ['WORK']; os.makedirs(W,exist_ok=True); env=dict(os.environ,WORK=W); ok=True
MAR={3:dict(A0='.02',A1='.03',A2='.015',A3='.008',A4='.003',B='.0005',B9='.0005',E4='.0005',E1='.0005',C='.0005',F='.0005'),2:dict(G1='.002',G2='.005',G3='.003')}
INF=None
# region: d, rho1, rho2, U1, U2, constant printed in the paper
TAB=[(3,'0.2','0.5','0',INF,.0150),(3,'0.5','0.7','0',INF,.0132),(3,'0.7','0.8','0',INF,.0087),(3,'0.8','0.85','0',INF,.0046),(3,'0.85','0.88','0',INF,.0016),(3,'0.88','0.915','0',INF,.00021),(3,'0.915','0.92','0','32',.00023),(3,'0.915','0.92','50',INF,.00023),
 (3,'0.92','0.929','0','25',.00022),(3,'0.92','0.929','70',INF,.00022),(3,'0.92','1','0','21',.00022),(3,'1','1.2','0','16',.00017),(2,'0.1','0.15','0','25',.0040),(2,'0.15','0.2','0','30',.0040),(2,'0.2','0.5','0','35',.0038),(2,'0.5','0.6','0','30',.0038),(2,'0.6','0.7','0','20',.0011),(2,'0.7','0.8','0','13',.0011),(2,'0.8','1','0','10',.0011)]
def want(n,c):
    global ok; print(('as expected  ' if c else 'NOT AS EXPECTED  ')+n,flush=True); ok&=bool(c)
def exe(d):
    f=os.path.join(W,'cert_c%d'%d)
    if not os.path.exists(f): subprocess.check_call([os.environ.get('CXX','c++'),'-O2','-std=c++17','-ffp-contract=off','-w','-DDM_=%d'%d,'-o',f,os.path.join(H,'cert_c.cpp')])
    return f
def binsC(d):
    f=os.path.join(W,'c%d.txt'%d)
    if not os.path.exists(f): print('bins of program C:',subprocess.run([sys.executable,'-I','-B',os.path.join(H,'bins_c%d.py'%d),'256' if d==3 else '1500',f],capture_output=True,text=True).stdout.strip()[:40],flush=True)
    return f
def raised(d):
    """the table of trial states with every energy raised by 10^-5, as in program D"""
    f=os.path.join(W,'raised%d.txt'%d)
    open(f,'w').write(''.join('%s %.13f %s\n'%(a,float(g)-1.0001e-5/(2*d),k) for a,g,k in (l.split() for l in open(os.path.join(H,'states%dd.txt'%d)))))
    return f
def runC(d,t,m):
    s=open(os.path.join(H,'trees',t+'.tree')).read()
    return subprocess.run([exe(d),'P',binsC(d),raised(d),m],input=s,capture_output=True,text=True).stdout.strip().split('\n')[-1]
def bins(d):
    f=os.path.join(W,'b%d.npy'%d)
    if not os.path.exists(f): print(subprocess.run([sys.executable,'-I','-B',os.path.join(H,'bins_d.py'),str(d),'400' if d==3 else '2400',f],capture_output=True,text=True).stdout.strip()[:120],flush=True)
def runD(d,ts,sample=1,mar=None):
    bins(d); out=''
    for t in ts: out+=subprocess.run([sys.executable,'-B',os.path.join(H,'cert_d.py'),str(d),mar or MAR[d][t],t],capture_output=True,text=True,env=dict(env,SAMPLE=str(sample))).stdout
    return out
def boxes(d,drop=None):
    r=[]
    for t in MAR[d]:
        for b in json.load(open(os.path.join(W,'accepted_%d_%s.json'%(d,t)))):
            if b[5]: r.append((b[0],)+tuple(Fr(x) for x in b[1:5]))
    if drop is not None: del r[drop]
    return r
def covered(bs,r1,r2,U1,U2):
    """exact: every elementary rectangle of (r1,r2) x (U1,U2) lies in one box; for boxes in 1/U the ends are inverted, None means infinity"""
    r1,r2,U1=Fr(r1),Fr(r2),Fr(U1); U2=None if U2 is None else Fr(U2)
    q=[(a,b)+((u,v) if g!=1 else (1/v,None if u==0 else 1/u)) for g,a,b,u,v in bs]; xs=sorted({r1,r2}|{x for b in q for x in b[:2] if r1<x<r2})
    for a,c in zip(xs,xs[1:]):
        col=[b for b in q if b[0]<=a and b[1]>=c]; us=sorted({U1}|({U2} if U2 is not None else set())|{y for b in col for y in b[2:] if y is not None and y>U1 and (U2 is None or y<U2)})
        for p,s in list(zip(us,us[1:]))+([(us[-1],None)] if U2 is None else []):
            if not any(b[2]<=p and (b[3] is None or (s is not None and b[3]>=s)) for b in col): return False
    return True
# the numbers 0.2, 0.915, ... of the paper are decimal; the ends of the boxes are doubles.  A box end within 10^-15 of a decimal number of the table is taken as this number.
def snap(bs):
    D=sorted({Fr(x) for t in TAB for x in (t[1],t[2])}); return [(g,)+tuple(next((d for d in D if abs(d-x)<Fr(1,10**15)),x) for x in (a,b))+(u,v) for g,a,b,u,v in bs]
part=sys.argv[1]
if part=='C':
    n=0
    for d in MAR:
        for t,m in MAR[d].items():
            o=runC(d,t,m); x=re.search(r'PROVED roots (\d+) leaves (\d+) outside (\d+) refused 0 constant n0>=([\d.e-]+)',o); ok&=x is not None; print('d',d,'tree',t,'margin',m,':',o,flush=True); n+=int(x.group(1)) if x else 0
    print('root boxes',n); ok&=n==317
elif part[0]=='D':
    d,ts=dict(D3a=(3,['A0','A1','A2','A3','A4','C','F']),D3b=(3,['B','B9','E4']),D3c=(3,['E1']),D2=(2,['G1','G2','G3']))[part]; o=runD(d,ts); print(o,end=''); ok&=len(re.findall(r'refused leaves 0 roots refused 0 ',o))==len(ts)
elif part=='cover':
    for d,r1,r2,u1,u2,c in TAB:
        x=covered(snap(boxes(d)),r1,r2,u1,u2); ok&=x; print('d %d  density [%s,%s]  U from %s to %s  covered: %s'%(d,r1,r2,u1,u2 or 'infinity',x))
elif part=='controls':
    b=snap(boxes(3)); want('U <= 22 at density [0.92,1] is not covered',not covered(b,'0.92','1','0','22')); want('density [0.915,0.93], every U, is not covered',not covered(b,'0.915','0.93','0',None))
    want('one root box removed: the row [0.5,0.7] is not covered (3 trials)',all(not covered(snap(boxes(3,drop=i)),'0.5','0.7','0',None) for i in (34,40,46)))
    o=[runC(3,t,'.05') for t in ('B','C')]; want('margin raised from 0.0005 to 0.05: program C refuses trees B and C: '+' | '.join(re.sub('.*?(refused \\d+).*','\\1',x) for x in o),all('refused 0' not in x for x in o))
    f=os.path.join(W,'accepted_3_B9.json'); keep=open(f).read(); o=runD(3,['B9'],4,'.05'); open(f,'w').write(keep); k=int(re.search(r'roots refused (\d+)',o).group(1)); want('the same for program D, tree B9, every fourth root box: refused %d'%k,k>0)
elif part=='insulator':
    for d,us in ((3,['26','30','40','60','100']),(2,['20','30','60'])):
        bins(d); o=subprocess.run([sys.executable,'-B',os.path.join(H,'insulator.py'),str(d),'pt']+us,capture_output=True,text=True,env=env).stdout; print(o,end=''); v=[float(x) for x in re.findall(r'best value (-?[\d.]+)',o)]; want('d=%d, one particle per site, insulator: best values all negative'%d,len(v)==len(us) and max(v)<0)
else: ok=False
print('RESULT higher',part,'OK' if ok else 'FAIL')
