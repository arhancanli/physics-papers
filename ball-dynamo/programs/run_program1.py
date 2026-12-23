"""usage: run_program1.py OUT.jsonl [m ...|high]   Proves the statements of statements.jsonl (all; those with K = 72 and the given m; or those above Rm = 57, with K = 84) with program 1.
One JSON line per statement is appended to OUT.jsonl; statements that are already there with "ok": true are skipped, so the run can be interrupted."""
import json,os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from program1 import *
C0=53.5625
def slow(A):
    e,V=np.linalg.eig(A); i=np.argmax(e.real); v=V[:,i]; f,L=np.linalg.eig(A.T); w=L[:,np.argmin(abs(f-e[i]))]
    v=(v/v[np.argmax(abs(v))]).real; w=(w/w[np.argmax(abs(w))]).real; v/=np.linalg.norm(v); return e[i].real,v,w/(w@v)
def makeH(M,R,g,kind,cc):
    """the proposed matrix H: identity, Lyapunov solution, or Lyapunov solution with the slow mode treated apart"""
    if kind=='one': return np.eye(M.N)
    A=np.diag(-M.k2-g)+R*M.W; D=np.diag(2*M.k2)
    if kind=='lyap': H=lyapsolve(A,D)
    else:
        lam,v,w=slow(A); P=np.eye(M.N)-np.outer(v,w); Q=P.T@D@P; H=lyapsolve(A-(lam+20)*np.outer(v,w),(Q+Q.T)/2)-np.sign(lam)*cc*np.outer(w,w)
    return (H+H.T)/2
def points(d):
    if 'rho' in d: return [C0+d['rho']*(1+1j),C0+d['rho']*(-1+1j)]     # the other two corners are complex conjugates
    return sorted({d['a'],d['b']})
def prove(M,d,U):
    B=Box(M,makeH(M,d['center'],d['g'],d['kind'],d['cc']),U); n=B.inertia(); return n==d['neg'] and all(B.neg(R,d['g']) for R in points(d))
def main():
    here=os.path.dirname(os.path.abspath(__file__)); OUT=sys.argv[1]; sel=sys.argv[2:]; ms={int(x) for x in sel if x!='high'}
    S=[json.loads(x) for x in open(os.path.join(here,'statements.jsonl'))]; S=[d for d in S if not sel or (d['K']>72 if 'high' in sel else d['K']==72 and d['m'] in ms)]; key=lambda d:json.dumps([d[k] for k in ('m','K','a','b','g','neg')])
    done={key(d) for d in map(json.loads,open(OUT)) if d['ok']} if os.path.exists(OUT) else set()
    U=float(umax2().sqrt().upper())*(1+1e-12); T0=time.time(); M=None; Zs={}; bad=0
    print('bound for max|u|: %.6f'%U,flush=True)
    for d in S:
        if key(d) in done: continue
        if M is None or (M.m,M.K)!=(d['m'],d['K']):
            if d['K'] not in Zs: Zs={d['K']:Zeros(d['K'])}
            M=None; M=Mode(d['m'],d['K'],Zs[d['K']],verbose=True)
        d['N']=M.N; d['ok']=bool(prove(M,d,U)); bad+=not d['ok']; print(json.dumps(d),'%d s'%(time.time()-T0),flush=True); open(OUT,'a').write(json.dumps(d)+'\n')
    print('RESULT program 1: %d statements, %s'%(len(S),'all proved, OK' if not bad else '%d NOT PROVED'%bad))
if __name__=='__main__': main()
