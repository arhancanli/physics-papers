"""Negative controls for the planar certificate: two altered certificates must be refused by planar_a.py and planar_b.py. usage: refuse_planar.py data/cert_mr.json.gz a|b"""
import sys,json,gzip,subprocess,tempfile,os
c=json.load(gzip.open(sys.argv[1],'rt')); which=sys.argv[2]; bad=0
def alter(name):
    d=json.loads(json.dumps(c))
    if name=='all a5 set to zero': d['a5']={k:'0' for k in d['a5']}
    else: d['families']=[f for f in d['families'] if f['charge']==0]
    return d
for name in ('all a5 set to zero','only operators with |I| = |J|'):
    with tempfile.TemporaryDirectory() as t:
        f=os.path.join(t,'altered.json.gz'); json.dump(alter(name),gzip.open(f,'wt'))
        r=subprocess.run([sys.executable,'-I','planar_%s.py'%which,f],capture_output=True,text=True)
    out=r.stdout; ok='RESULT %s VERIFIED'%which.upper() not in out and 'RESULT' in out; bad+=not ok
    print('CHECK %s refused by planar_%s: %s'%('PASS' if ok else 'FAIL',which,name)); print('    '+(out.strip().split(chr(10))[-1] if out.strip() else r.stderr[-300:]))
print('RESULT refuse_planar %s %s'%(which,'PASS' if bad==0 else 'FAIL'))
