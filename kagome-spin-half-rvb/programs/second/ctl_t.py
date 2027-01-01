"""Control: ctl_t.py KIND:ROWS nA PROCS FILE T : the candidate with a false value T of t (below the computed end of the interval). Also with multiples of the identity added to M, so that condition (C1) becomes true; then (C3) must fail. Every run must say NOT certified."""
import sys,os,subprocess,tempfile,numpy as np
k,nA,pr,f,t=sys.argv[1:6]; H=os.path.dirname(os.path.abspath(__file__)); c=dict(np.load(f)); c['t']=np.float64(t)
with tempfile.TemporaryDirectory() as d:
    g=os.path.join(d,'c.npz'); np.savez(g,**c); bad=0
    for eps in ('1e-9','1e-3','1e-2','1e-1','1'):
        o=subprocess.run([sys.executable,'-B',os.path.join(H,'certrun.py'),k,nA,pr,g],capture_output=True,text=True,env=dict(os.environ,EPS=eps)).stdout; l=[x for x in o.split('\n') if x.startswith('RESULT')]; print('EPS',eps,'|',' | '.join(x[:170] for x in o.split('\n')[:3])); bad+=not(l and 'NOT certified' in l[0])
print('RESULT control t =',t,'NOT certified in all five runs' if bad==0 else 'accepted: ERROR')
