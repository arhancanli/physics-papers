"""usage: run_program2.py OUT.jsonl [m ...|high]   The same for program 2, which computes its own matrices and its own H.
Statements that are already in OUT.jsonl with "ok2": true are skipped, so the run can be interrupted."""
import json,os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from program2 import *
def slow(A):
    e,V=np.linalg.eig(A); i=np.argmax(e.real); f,L=np.linalg.eig(A.T); j=np.argmin(abs(f-e[i])); v,w=V[:,i],L[:,j]
    v=(v/v[abs(v).argmax()]).real; w=(w/w[abs(w).argmax()]).real; return e[i].real,v,w/(w@v)
def makeH(M,d):
    if d['kind']=='one': return np.eye(M.N)
    A=d['center']*M.W[0]-np.diag(M.kf**2+d['g']); Q=np.diag(2*M.kf**2)
    if d['kind']=='lyap': H=lyapsolve(A,Q)
    else:
        la,v,w=slow(A); P=np.eye(M.N)-np.outer(v,w); q=P.T@Q@P; H=lyapsolve(A-(la+20)*np.outer(v,w),(q+q.T)/2)-np.sign(la)*d['cc']*np.outer(w,w)*(v@v)
    return (H+H.T)/2
def prove(M,d,U):
    B=Form(M,makeH(M,d),U); c=(d['a']+d['b'])/2; r=d.get('rho')
    pts=sorted({d['a'],d['b']}) if r is None else [c+r+1j*r,c-r+1j*r]
    return B.inertia()==d['neg'] and all(B.neg(R,d['g']) for R in pts)
def matrices(m,K,Z=None):
    ctx.prec=HI; M=M2(m,K,Z or zeros(K)); ctx.prec=LO; return M
def main():
    here=os.path.dirname(os.path.abspath(__file__)); OUT=sys.argv[1]; sel=sys.argv[2:]; ms={int(x) for x in sel if x!='high'}
    S=[json.loads(x) for x in open(os.path.join(here,'statements.jsonl'))]; S=[d for d in S if not sel or (d['K']>72 if 'high' in sel else d['K']==72 and d['m'] in ms)]; key=lambda d:json.dumps([d[k] for k in ('m','K','a','b','g','neg')])
    done={key(d) for d in map(json.loads,open(OUT)) if d['ok2']} if os.path.exists(OUT) else set()
    U=math.sqrt(speed2())*(1+1e-12); T0=time.time(); M=None; Zs={}; bad=0
    print('bound for max|u|: %.6f'%U,flush=True)
    for d in S:
        if key(d) in done: continue
        if M is None or (M.m,M.K)!=(d['m'],d['K']):
            if d['K'] not in Zs: ctx.prec=HI; Zs={d['K']:zeros(d['K'])}
            M=None; M=matrices(d['m'],d['K'],Zs[d['K']])
        d['N']=M.N; d['ok2']=bool(prove(M,d,U)); bad+=not d['ok2']; print(json.dumps(d),'%d s'%(time.time()-T0),flush=True); open(OUT,'a').write(json.dumps(d)+'\n')
    print('RESULT program 2: %d statements, %s'%(len(S),'all proved, OK' if not bad else '%d NOT PROVED'%bad))
if __name__=='__main__': main()
