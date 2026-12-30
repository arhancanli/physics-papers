# Controls of inequality (I): both programs at q=1.05 with small, coarse settings.  Only the finite eigenvalue is compared (at these settings the error terms are large, so no run gives a certificate).
# Unchanged force: below 1.  Exchange term with the other sign: above 1.  3P2-3F2 part of U times 2.4 (D(0) unchanged, so the pair is still unbound): above 1.
import json,os,re,subprocess,sys,tempfile
H=os.path.dirname(os.path.abspath(__file__)); d=json.load(open(H+'/data/strength.json'))
for ch in d['channels']:
    if ch['name']=='3P2': ch['c']=[[[repr(float(v)*2.4**.5) for v in row] for row in t] for t in ch['c']]
T=tempfile.mkdtemp(); json.dump(d,open(T+'/strength24.json','w')); ok=True
def run(cmd,strength,pat):
    e=dict(os.environ,OMP_NUM_THREADS='1',OPENBLAS_NUM_THREADS='1',VECLIB_MAXIMUM_THREADS='1')
    if strength: e['STRENGTH']=strength
    r=subprocess.run([sys.executable,'-I','-B',H+'/'+cmd[0]]+cmd[1:],capture_output=True,text=True,env=e); m=re.findall(pat,r.stdout); return max(float(x) for x in m) if m else float('nan')
p1=['p1_interval.py','1.05','1.05','rmax=12','nf=7','ng=12','nsub=8','xf=2','JM=15','J2=9']; p2=['p2_point.py','1.05','tol=.25','R=8','wmax=2.5','Jc=5','Js=5','fa=.6','batch=1']
for name,x1,x2,s in (('unchanged',[],[],None),('exchange term with the other sign',['sign=-1'],['sgn=-1'],None),('3P2-3F2 part times 2.4',[],[],T+'/strength24.json')):
    a=run(p1+x1,s,r'lambda \{1: ([\d.]+)'); b=run(p2+x2,s,r'm=1/2 theta ([\d.]+)'); good=(a<1 and b<1) if name=='unchanged' else (a>1 and b>1); ok&=good
    print('%-36s program 1: %.4f   program 2: %.4f   %s'%(name,a,b,('below 1' if name=='unchanged' else 'above 1, control fails as it must') if good else 'UNEXPECTED'),flush=True)
print('RESULT controls of (I)','OK' if ok else 'FAIL')
