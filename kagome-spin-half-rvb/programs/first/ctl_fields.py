"""Controls of fields.py: ctl_fields.py W0.npz W1.npz : nine false statements about window, r and patch, each given to two30.py and verify30.py.
Each one is a real test: with a copy of the programs in which fields.py accepts everything, the same file is PROVED (the inequality in it is true, only the name is false). With fields.py it must be refused by the line "RESULT NOT proved, REFUSED: ..."; a crash does not count as a refusal."""
import sys,os,subprocess,tempfile,shutil,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); a,b=map(os.path.abspath,sys.argv[1:3]); bad=0; n=0; real=0
def run(folder,prog,f,window): o=subprocess.run([sys.executable,'-B',os.path.join(folder,prog),f],capture_output=True,text=True,env=dict(os.environ,WINDOW=window,F30=folder)); return ([x for x in o.stdout.split('\n') if x.startswith('RESULT')] or [''])[-1]
with tempfile.TemporaryDirectory() as d:
    def var(src,name,**k): z=dict(np.load(src)); z.update({q:np.array(v) for q,v in k.items()}); p=os.path.join(d,name); np.savez(p,**z); return p
    blind=os.path.join(d,'blind'); shutil.copytree(H,blind,ignore=shutil.ignore_patterns('__pycache__','.*')); open(os.path.join(blind,'fields.py'),'w').write('def check(D): return "no test of the fields"\n')
    files=[(a,'W1','file of W_0 given out as W_1'),(b,'W0','file of W_1 given out as W_0'),(var(b,'k0.npz',window='W0',k0=-1),'W0','W_1 written as W_0, w a step back'),(b,'T1','file of W_1 given out as T_1'),(a,'','no window named'),
           (var(a,'r1.npz',rc=67/64+2.**-20),'W0','W_0 with r = 67/64 + 2^-20'),(var(b,'r2.npz',rc=67/64-2.**-20),'W1','W_1 with r = 67/64 - 2^-20'),(var(a,'q1.npz',rows='65'),'W0','W_0, another patch (rows 65)'),(var(b,'q2.npz',rows='65'),'W1','W_1, another patch (rows 65)')]
    for p in ('two30.py','verify30.py'):
        for f,w,t in files:
            x,y=run(H,p,f,w),run(blind,p,f,w); ok=x.startswith('RESULT NOT proved, REFUSED:'); r=' PROVED ' in y and 'NOT proved' not in y; n+=1; bad+=not ok; real+=r
            print('%-12s %-34s %s | without the test: %s | %s'%(p,t,'refused' if ok else 'NOT REFUSED: ERROR','proved' if r else 'NOT PROVED: no real test',x[:110]),flush=True)
print('RESULT control fields: %d false statements, %d accepted, %d of them would be proved without the test of the fields'%(n,bad,real))
