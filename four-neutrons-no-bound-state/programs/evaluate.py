# Reads the logs of the 72 intervals (program 1) and of the 95 values, 94 steps and end pieces (program 2) and decides whether inequality (I) is certified for every q in [0,infinity) by each program.
# usage: evaluate.py [LOGFOLDER]  (default: logs) ; writes the table of the paper; last line RESULT COMPLETE or RESULT INCOMPLETE
import glob,os,re,sys
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,H); R=sys.argv[1] if len(sys.argv)>1 else H+'/logs'; bad=[]; quiet='-q' in sys.argv
def need(ok,s):
    if not quiet: print(('ok   ' if ok else 'FAIL ')+s)
    if not ok: bad.append(s)
def qgrid2(): # the 95 values, the same formula as p2_steps.qgrid
    q=1e-4; Q=[q]
    while q<32: f=1.25 if q<.004 else 1.17 if q<.02 else 1.15 if q<.1 else 1.13 if q<.3 else 1.1 if q<10 else 1.12; q=min(32.,float('%.6g'%(q*f))); q=32. if q>31 else q; Q.append(q)
    return Q
from p1_grid import grid
BAD=re.compile(r'\bnan\b|\binf\b|Traceback|Killed|memory limit|NOT BELOW|\bFAIL|\bPART\b'); num=r'([-+0-9.e]+)'
G=grid(); F=sorted(glob.glob(R+'/p1/*.txt')); iv={}; up=(0,9); raw=[9.]
for f in F:
    t=open(f).read()
    if BAD.search(t): need(False,'clean log '+os.path.basename(f))
    for a,b,v in re.findall(r'^RESULT %s %s %s OK'%(num,num,num),t,re.M): iv[float(a),float(b)]=float(v); raw.append(float(re.search(r'largest \(raw/bound-1\) (\S+)',t)[1])); len(re.findall(r' SUM ',t))==2 or need(False,'both ends of the interval '+a)
    m=re.search(r'^RESULT ABOVE (\S+) norm bound (\S+) OK',t,re.M); up=(float(m[1]),float(m[2])) if m else up
raw=raw[1:] or raw
need(len(F)==73,'program 1: %d of 73 logs'%len(F)); need(sorted(iv)==G,'program 1: %d intervals, exactly those of p1_grid.py'%len(iv)); K=sorted(iv) or [(9,9)]
need(K[0][0]==0 and all(x[1]==y[0] for x,y in zip(K[:-1],K[1:])) and K[-1][1]==up[0],'program 1: the intervals join without a hole from 0 to %g, one piece for all larger q'%K[-1][1])
m1=max(list(iv.values())+[up[1]]); need(m1<1,'program 1: largest bound %.4f on %s; q>=%g: %.4f'%(m1,max(iv,key=iv.get) if iv else None,up[0],up[1])); need(max(raw)<=1e-9,'program 1: raw values of the weight never above the box bound')
Q=qgrid2(); F=sorted(glob.glob(R+'/p2/*.txt')); r={}; chk=[9.]; eps={}; low=[]; ab=(0,9)
for f in F:
    t=open(f).read()
    if BAD.search(t): need(False,'clean log '+os.path.basename(f))
    for a,v,c in re.findall(r'^RESULT q (\S+) bound (\S+) .*raw check (\S+) OK',t,re.M): r[float(a)]=float(v); chk.append(float(c))
    for i,a,b,x,y in re.findall(r'^EPS (\d+) (\S+) (\S+) (\S+) (\S+)',t,re.M): eps[int(i)]=(float(a),float(b),float(x),float(y))
    low+=[tuple(map(float,z)) for z in re.findall(r'^RESULT BELOW (\S+) \S+ factor (\S+) inner (\S+) outer (\S+) strip (\S+)',t,re.M)]; m=re.search(r'^RESULT ABOVE (\S+) HS bound (\S+)',t,re.M); ab=(float(m[1]),float(m[2])) if m else ab
chk=chk[1:] or chk; need(len(F)==99,'program 2: %d of 99 logs'%len(F)); need(sorted(r)==Q,'program 2: %d of 95 values'%len(r)); need([eps.get(i,(0,0))[:2] for i in range(94)]==list(zip(Q[:-1],Q[1:])),'program 2: %d steps join neighbouring values'%len(eps))
S=[(max(r.get(a,9),r.get(b,9))*(1+y+5e-5)+x+5e-5,a,b) for a,b,x,y in eps.values()] or [(9,0,0)]; lo=min([r.get(z[0],9)*z[1]+z[2]+z[3]+z[4]+2e-4 for z in low]+[9]) # roundings of the printed digits added
need(max(S)[0]<1,'program 2: largest bound between neighbours %.4f on [%g,%g]; largest single value %.4f at q=%g'%(max(S)+(max(r.values(),default=9),max(r,key=r.get) if r else 0))); need(lo<1 and all(z[0]==Q[0] for z in low),'program 2: all q<=%g: %.4f'%(Q[0],lo)); need(ab[0]==Q[-1] and ab[1]<1,'program 2: all q>=%g: %.4f'%ab); need(max(chk)<=1e-9,'program 2: majorant of the weight never below a raw value')
if not bad and not quiet:
    print('range of q | program 1 | program 2')
    for a,b in ((0,.003),(.003,.1),(.1,.5),(.5,.75),(.75,1),(1,1.5),(1.5,2),(2,4),(4,10),(10,32)):
        p1=[v for (x,y),v in iv.items() if x<b and y>a]; p2=[s for s,x,y in S if x<b and y>a]+([lo] if a==0 else []); print('%g to %g | %.4f | %.4f'%(a,b,max(p1),max(p2)))
    print('32 to infinity | %.4f | %.4f'%(up[1],ab[1]))
print('RESULT COMPLETE: theta <= %.4f (program 1), theta <= %.4f (program 2)'%(m1,max(max(S)[0],lo,ab[1])) if not bad else 'RESULT INCOMPLETE: %d problems, first: %s'%(len(bad),bad[0])); sys.exit(0 if not bad else 1)
