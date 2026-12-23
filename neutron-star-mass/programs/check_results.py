# Reads the logs of programs 1 and 2 in a folder and compares them with each other and with the values printed in the paper.
# usage: check_results.py LOGDIR [need ...]     need: groups that must be complete (bare 1 1.5 2 radius cores radiuscores hand control prog3 cores3 figure); default: check what is there
import sys,re,glob,os
D=sys.argv[1]; need=sys.argv[2:]; bad=[]; seen={}
text=lambda pat:'\n'.join(open(f).read() for f in sorted(glob.glob(os.path.join(D,pat))))
num=r'([-+0-9.e]+)'
def say(ok,s): print(('ok    ' if ok else 'WRONG ')+s); bad.append(s) if not ok else None
def meet(a,b): return a[0]<=b[1] and b[0]<=a[1]
def shows(iv,v,d): return iv[0]>=v-.5*10**-d-1e-12 and iv[1]<=v+.5*10**-d+1e-12     # the interval rounds to v at d decimals
C=0.085128011; MASS={'1':4.1017,'1.5':3.3806,'2':2.9667}; BARE={'1':4.0713,'1.5':3.3242,'2':2.8789}
CORE={'1':dict(SLy=4.102,FPS=4.096,WFF1=4.090,AP4=4.097,MPA1=4.101,MS1=4.151,ENG=4.096),'2':dict(SLy=2.967,FPS=2.948,WFF1=2.918,AP4=2.947,MPA1=2.995,MS1=3.149,ENG=2.979)}
RAD={('1','1.4'):(15.09,1.107),('1','2.0'):(16.21,1.174),('1.5','1.4'):(13.39,1.673),('1.5','2.0'):(14.23,1.821),('2','1.4'):(12.51,2.221),('2','2.0'):(13.09,2.489)}  # upper bound for R, lower bound for the density
RCORE=dict(SLy=13.09,FPS=12.89,WFF1=12.61,AP4=12.90,MPA1=13.25,MS1=14.95,ENG=13.09)  # last row of Table 2: upper bounds, rounded up
two=text('prog2_*.log'); one=text('prog1_*.log')
P2={}
for f,s,c,st,a,b,ma,mb in re.findall(r'RESULT MAX f=(\S+) slope=(\S+) core=(\S+) (\w+) M_max \['+num+','+num+r'\] = \['+num+','+num+r'\]',two): P2[f,s,c]=((float(a),float(b)),(float(ma),float(mb)),st=='OK')
P1={}; side={}
for f,s,a,b,ma,mb,st in re.findall(r'RESULT CENTRE\+CAPS f=(\S+) slope=(\S+) .*?M_max \['+num+','+num+r'\] = \['+num+','+num+r'\] Msun .*?(OK|INCOMPLETE)',one): P1[f,s]=((float(a),float(b)),(float(ma),float(mb)),st=='OK')
for w,f,s,st in re.findall(r'RESULT (RIGHT|LEFT) f=(\S+) slope=(\S+) .*?(OK|INCOMPLETE)',one): side[w,f,s]=st=='OK'
full=lambda f,s='1':P1[f,s][2] and side.get(('RIGHT',f,s)) and side.get(('LEFT',f,s))
for f in ('bare','1','1.5','2'):
    k2=P2.get((f,'1','SLy')); k1=P1.get((f,'1')); v,d,i=(C,9,0) if f=='bare' else (MASS[f],4,1); name='C (no crust)' if f=='bare' else 'largest mass, rho0=%s'%f
    if k2: say(k2[2] and shows(k2[i],v,d),'program 2 %s: [%.12g,%.12g] rounds to %s'%(name,*k2[i],v)); seen.setdefault(f,set()).add(2)
    if k1: say(bool(full(f)) and shows(k1[i],v,d),'program 1 %s: [%.12g,%.12g] rounds to %s, caps/right/left %s'%(name,*k1[i],v,[k1[2],side.get(('RIGHT',f,'1')),side.get(('LEFT',f,'1'))])); seen.setdefault(f,set()).add(1)
    if k1 and k2: say(meet(k1[0],k2[0]),'programs 1 and 2 agree on %s'%name)
if ('bare','1','SLy') in P2:
    lo,hi=P2['bare','1','SLy'][1]
    for f,v in BARE.items(): say(shows((lo/float(f)**.5,hi/float(f)**.5),v,4),'no crust, rho0=%s: %.6f rounds to %s'%(f,lo/float(f)**.5,v))
for f,t in CORE.items():
    for c,v in t.items():
        if (f,'1',c) in P2 and c!='SLy': k=P2[f,'1',c]; say(k[2] and shows(k[1],v,3),'program 2 core %s, rho0=%s: %.6f rounds to %s'%(c,f,k[1][0],v)); seen.setdefault('cores',set()).add((f,c))
for c,r1,r2 in re.findall(r'RESULT RADIUS f=2 core=(\w+) M=2.0 OK .*? R \['+num+','+num+r'\] km',two):
    if c!='SLy': say(float(r2)<=RCORE[c] and float(r1)>RCORE[c]-.01,'program 2 core %s, rho0=2, R(2.0)=%s km, bound %s'%(c,r2,RCORE[c])); seen.setdefault('radiuscores',set()).add(c)
rad={}
for f,M,a,b,r1,r2 in re.findall(r'RESULT RADIUS f=(\S+) core=SLy M=(\S+) OK .*?eps_c/2.7e14 \['+num+','+num+r'\] R \['+num+','+num+r'\] km',two): rad[2,f,M]=(float(r1),float(r2),float(a))
for f,M,e,r1,r2 in re.findall(r'RESULT RADIUS f=(\S+) M=(\S+) .*?bracket True .*?eps_c/2.7e14 \['+num+r' [^\]]*\] R \['+num+','+num+r'\] km OK',one): rad[1,f,M]=(float(r1),float(r2),float(e)-1e-5)
for (p,f,M),(a,b,e) in sorted(rad.items()): say(b<=RAD[f,M][0] and a>RAD[f,M][0]-.02 and e>=RAD[f,M][1],'program %d radius rho0=%s M=%s: R in [%.6g,%.6g] km, bound %s; density %.6g, bound %s'%(p,f,M,a,b,RAD[f,M][0],e,RAD[f,M][1])); seen.setdefault('radius',set()).add((p,f,M))
for f,M in RAD:
    if (1,f,M) in rad and (2,f,M) in rad: say(meet(rad[1,f,M],rad[2,f,M]),'programs 1 and 2 agree on the radius, rho0=%s M=%s'%(f,M))
hand=re.findall(r'RESULT CMIN f=(\S+) core=(\S+) P=\S+ c>=\S+ .*?M<='+num,two)
for f,c,m in hand: say(float(m)<(P2.get((f,'1',c),(0,(2.9,0)))[1][0]),'program 2 low pressures rho0=%s core %s: M<=%s'%(f,c,m)); seen.setdefault('hand',set()).add(2)
for f,m in re.findall(r'RESULT HAND f=(\S+) .*?M<='+num,one): say(float(m)<=1.9553,'program 1 low pressures rho0=%s: M<=%s'%(f,m)); seen.setdefault('hand',set()).add(1)
for p,k in ((2,P2.get(('bare','3','SLy'))),(1,P1.get(('bare','3')))): # control: dp/d eps <= 1/3
    if k: say(not shows(k[0],C,9) and shows(k[0],0.05168,5),'control, program %d with dp/d eps<=1/3: [%.9g,%.9g] is refused as a value of C'%(p,*k[0])); seen.setdefault('control',set()).add(p)
if 'RESULT prog3' in text('prog3*.log'):
    t=text('prog3*.log')
    for f,m,r in re.findall(r'rho0 (\S+) no crust .*? SLy crust '+num+r' .*?R\(2\.0\) '+num,t): say(shows((float(m),float(m)),MASS[f],4) and float(r)<=RAD[f,'2.0'][0],'program 3 rho0=%s: %s Msun, R(2.0)=%s km'%(f,m,r)); seen.setdefault('prog3',set()).add(f)
    for f,c,m,_,r in re.findall(r'rho0 (\S+) (\w+) M_max '+num+r'( R\(2\.0\) '+num+')?',t):
        say(shows((float(m),float(m)),CORE[f][c],3) and (f=='1' or RCORE[c]-.01<float(r)<=RCORE[c]),'program 3 core %s rho0=%s: %s %s'%(c,f,m,r)); seen.setdefault('cores3',set()).add((f,c))
    log={}
    for k,r,m in re.findall(r'curve (\S+) p_c \S+ R '+num+' M '+num,t): log.setdefault(k,[]).append((float(r),float(m)))
    if log: # the coordinates printed in the source of Figure 1 against program 3 and the separate integration of check_figure.py
        tex=re.findall(r'coordinates \{(.*?)\}',open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','static-star-comparison.tex')).read()); same='RESULT check_figure OK' in text('figure.log')
        for (k,q),x in zip(log.items(),tex): x=[tuple(map(float,z.split(','))) for z in re.findall(r'\((.*?)\)',x)]; say(same and len(x)==len(q) and all(abs(a-c)<.0056 and abs(b-d)<.00056 for (a,b),(c,d) in zip(x,q)),'figure, curve %s: %d points as printed'%(k,len(x))); seen.setdefault('figure',set()).add(k)
full_={'bare':2,'1':2,'1.5':2,'2':2,'radius':6,'cores':12,'radiuscores':6,'hand':2,'control':2,'prog3':3,'cores3':14,'figure':4}
for n in need:
    n,_,k=n.partition(':'); k=int(k) if k else full_[n]
    if len(seen.get(n,()))<k: say(False,'group %s incomplete: %d of %d'%(n,len(seen.get(n,())),k))
print('RESULT check_results','PASS' if not bad else 'FAIL (%d)'%len(bad)); sys.exit(1 if bad else 0)
