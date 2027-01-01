# Runs ref4 on energy rectangles and forms the chord in exact rationals. usage: ref4_drive.py JOBFILE LOG
# lines of JOBFILE: e0 e1 s1 s2 NX NY TL (e0, e1 decimals). A rectangle that is refused, or whose chord is below .002, is cut into two halves with a finer mesh (at most 5 times).
import sys,subprocess,os,re,time
from fractions import Fraction as Q
here=os.path.dirname(os.path.abspath(__file__)); t0=time.time(); PAD=Q(1,10**8); BIN=os.environ.get('BIN',here)
rx=re.compile(r'lam=(\S+) w=(\S+) s=(\S+) .* N (\d+) pairs (\d+): PASS lower (\S+) slope (\S+) upper (\S+) \| ang (\S+)')
def run(E,D,s,n):
    out=subprocess.run(['nice','-n','10',os.path.join(BIN,'ref4'),E,D,s]+n+['.98','1e-6','.4494897','1e-6','60'],capture_output=True,text=True).stdout.strip(); log.write(out+'\n'); log.flush(); m=rx.search(out); return (Q(m[6]),Q(m[7]),Q(m[8])) if m else None
def dec(q): return '%.12g'%float(q)
def do(a,b,s1,s2,mesh,depth):
    E=dec((a+b)/2); D=dec((b-a)/2+Q(1,10**9)); assert Q(E)-Q(D)<=a and Q(E)+Q(D)>=b; S1,S2,d=Q(s1),Q(s2),Q(D); n=['%d'%mesh[0],'%d'%mesh[1],'%.4g'%mesh[2]]; A=run(E,D,s1,n); B=run(E,D,s2,n) if A else None; v=None
    if A and B: v=min((S2*(A[0]-PAD+A[1]*e)-S1*(B[2]+PAD+B[1]*e))/(S2-S1) for e in (-d-Q(1,10**11),d+Q(1,10**11)))-PAD
    if v is not None and v>=Q(2,1000): log.write('REC %s %s heights %s %s mesh %s chord %.7f OK t %.0f\n'%(dec(a),dec(b),s1,s2,n,float(v),time.time()-t0)); log.flush(); return True
    log.write('SPLIT %s %s mesh %s chord %s\n'%(dec(a),dec(b),n,v and float(v))); log.flush()
    if depth==5: log.write('REC %s %s heights %s %s mesh %s chord None NOT\n'%(dec(a),dec(b),s1,s2,n)); return False
    c=Q(dec((a+b)/2)); f=(min(600,mesh[0]*1.2),min(2400,mesh[1]*1.2),max(.05,mesh[2]*.9)); x=do(a,c,s1,s2,f,depth+1); return do(c,b,s1,s2,f,depth+1) and x
log=open(sys.argv[2],'a'); n=k=0
for l in open(sys.argv[1]):
    if l.strip(): e0,e1,s1,s2,nx,ny,tl=l.split(); n+=1; k+=do(Q(e0),Q(e1),s1,s2,(int(nx),int(ny),float(tl)),0)
log.write('END\n'); log.close(); print('RESULT part %d of %d rectangles '%(k,n)+('OK' if k==n else 'NOT COMPLETE'))
