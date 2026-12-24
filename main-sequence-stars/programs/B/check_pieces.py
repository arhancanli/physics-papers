# checks the pieces of the certified main sequence: cells contiguous, every piece True, pieces joined at common masses by the uniqueness box of star (single shooting)
import sys,re,glob,subprocess
logs=sorted(glob.glob(sys.argv[1])); star=sys.argv[2]; Z=sys.argv[3]; lo,hi=float(sys.argv[4]),float(sys.argv[5])
num=r'([-+0-9.eE]+)'; iv=[]; evs={}; edges={}; ncell=0; smin,smax,rmin,rmax,tmin,tmax,gc,hw=9e9,-9e9,9e9,-9e9,9e9,-9e9,0,0; bad=0
for f in logs:
    t=open(f).read().split('\n'); t=[x for x in t if x.strip()]
    if not t or not t[-1].startswith('RESULT True curve'): print('NOT TRUE',f,t[-1][:100] if t else ''); bad+=1; continue
    prev=None; first=None
    for x in t:
        if x.startswith('CELL'):
            a,b=map(float,re.search(r'M=\['+num+','+num+r'\]',x).groups()); ncell+=1
            if prev is not None and not (a==prev[1] or b==prev[0]): print('GAP',f,a,b,prev); bad+=1
            prev=(a,b); iv.append((a,b)); hw=max(hw,b-a)
            s=list(map(float,re.search(r' s=\['+num+','+num,x).groups())); smin=min(smin,s[0]);smax=max(smax,s[1])
            s=list(map(float,re.search(r'dlnR=\['+num+','+num,x).groups())); rmin=min(rmin,s[0]);rmax=max(rmax,s[1])
            s=list(map(float,re.search(r'dTc=\['+num+','+num,x).groups())); tmin=min(tmin,s[0]);tmax=max(tmax,s[1])
            gc=max(gc,float(re.search(r'gc='+num,x).group(1)))
            ev=int(re.search(r' ev=(\d+) ',x).group(1)); evs.setdefault(ev,[]).append((a,b))
        if x.startswith('EDGE'):
            m=re.match(r'EDGE M='+num,x).group(1); e=[tuple(map(float,q)) for q in re.findall(r'\['+num+','+num+r'\]',x)]; edges.setdefault(m,[]).append((f,e))
iv.sort(); cov=lo; 
for a,b in iv:
    if a<=cov: cov=max(cov,b)
print('cells',ncell,'covered from',iv[0][0] if iv else None,'to',cov,'largest cell %.2e'%hw)
if not iv or iv[0][0]>lo or cov<hi: print('NOT COVERED'); bad+=1
nl=0
for m,l in sorted(edges.items(),key=lambda q:float(q[0])):
    if len(l)<2:
        if not (float(m) in (lo,hi)): print('single edge',m); bad+=1
        continue
    u=[sum((e[i][0]+e[i][1])/2 for _,e in l)/len(l) for i in range(4)]; r=3e-8
    o=subprocess.run([star,'0.70',Z,m]+['%.17g'%x for x in u]+['-n','1','-r',str(r),'-x','0.3'],capture_output=True,text=True).stdout
    c=list(map(float,re.search(r'^u (\S+) (\S+) (\S+) (\S+)',o,re.M).groups())) if 'RESULT True' in o else None
    ok=c is not None and all(abs(e[i][j]-c[i])<r*0.999 for _,e in l for i in range(4) for j in (0,1)); nl+=ok
    if not ok: print('LINK FAILED',m,o[:200]); bad+=1
print('links',nl,'| dlnL/dlnM in [%.4f,%.4f]  dlnR/dM in [%.4f,%.4f]  dlnTc/dM in [%.4f,%.4f]  largest central gradrad %.4f'%(smin,smax,rmin,rmax,tmin,tmax,gc))
for e in sorted(evs): print('events',e,'cells',len(evs[e]),'masses',min(a for a,b in evs[e]),max(b for a,b in evs[e]),'(2: radiative centre or a core only bounded, 3: convective core found)')
print('RESULT',bad==0 and smin>0,'check_curve')
