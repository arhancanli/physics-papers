# Test: one-sided bounds of the weight against raw values. Part 1: box bound of program 1 against the weight of program 2, with a control. Part 2: statements between neighbouring values of q, below 1e-4, above 32
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, p2_base, p1_weight, resource
sy=p1_weight.Sys(); rng=np.random.default_rng(5); tot=0
for T,N,rule in ((1e5,2200,True),(400.,1500,False)):
    p1_weight.TMAX,p1_weight.NTAB,p1_weight.TAILRULE=T,N,rule; ev=p1_weight.Env(sy,.5); o=[]
    for q in (.02,.3,1.,3.,8.,12.,13.,16.,20.,25.,32.):
        n=0; w=0.
        for _ in range(250):
            q2=q*1.07; r1=rng.uniform(0,27) if rng.random()<.6 else abs(2*q/3*(1+rng.normal()*.1)); r1=min(r1,27.); r2=r1+rng.uniform(.001,.05); x1=min(max(-1,-1+rng.exponential(.3)),.95); x2=min(1,x1+rng.uniform(.001,.05)); O,u=ev.inv(r1,r2,np.array([x1]),np.array([x2]),q,q2); Q=rng.uniform(q,q2); Mi=p2_base.Minv(Q,np.array([rng.uniform(r1,r2)]),np.array([rng.uniform(x1,x2)]))[0][0,0]
            for g in ([0,1],[2],[3],[4,5]): e=np.trace(Mi[np.ix_(g,g)])/np.linalg.eigvalsh(O[:,:,0][np.ix_(g,g)]).sum()-1; n+=e>1e-6; w=max(w,e)
        o.append((q,n,float('%.2g'%w))); tot+=n if rule else 0; ctl=(ctl if rule is False and q>.02 else 0)+(0 if rule else n)
    print('table of the program' if rule else 'CONTROL, short table (must show violations)','(q, violations of 1000, largest true/bound-1):',o,flush=True)
print('RESULT weight bound against the second program','OK' if tot==0 and ctl>0 else 'FAIL','MB %.0f'%(resource.getrusage(0).ru_maxrss/1e6))
import numpy as np, p2_base; from p2_steps import *
def M(q,a,c): # wS/4 as matrices for arrays a,c (same length)
    A=np.asarray(a); p3=A*A-2*A*c*q/3+q*q/9; P2=A*A+4*A*c*q/3+4*q*q/9; k2=.75*A*A+2*q*q/3; w=1+.5*(p3-q*q)/(p3+q*q); Dk=np.eye(NT)-p2_base.Gmat(k2); return (D0+(P2/(2*k2))[:,None,None]*(Dk-D0))*(w/4)[:,None,None]
def ratio(A,B): L=np.linalg.inv(np.linalg.cholesky(B)); return np.linalg.eigvalsh(L@A@np.swapaxes(L,-1,-2))[:,-1]
rng=np.random.default_rng(2); Q=qgrid(); worst=-9; share=0
for i in (0,5,14,22,30,38,46,54,60,66,72,80,88,92):
    q1,q2=Q[i],Q[i+1]; e=epsM(q1,q2)[0]; t=rng.random(1500); E=(1-t)*q1**2+t*q2**2; q=np.sqrt(E); s=2*q1/3; a=np.where(rng.random(1500)<.7,s*np.exp(rng.normal(size=1500)*.5),s*10**rng.uniform(-2,2.5,1500)); c=np.where(rng.random(1500)<.6,-1+rng.exponential(.1,1500),rng.uniform(-1,1,1500)); c=np.minimum(c,1); M1,M2=M(q1,a,c),M(q2,a,c); Mq=np.concatenate([M(q[j],a[j:j+1],c[j:j+1]) for j in range(1500)]); r=ratio((1-t)[:,None,None]*M1+t[:,None,None]*M2,Mq)-1; worst=max(worst,(r-e).max()); share=max(share,r.max()/e); print('q %.4g..%.4g epsM %.4f largest sample %.4f'%(q1,q2,e,r.max()),flush=True)
print('RESULT between',"OK" if worst<0 else "FAIL",'largest sample/epsM %.2f'%share)
q0=1e-4; a=np.concatenate([q0/3*10**rng.uniform(0,2.5,3000)]); c=rng.uniform(-1,1,3000); c[::3]=np.minimum(1,-1+rng.exponential(.05,1000)); m=0
M0=M(q0,a,c); f=np.where(a>=.002,1.0678,1.0678)
for z in (1e-9,2e-5,5e-5,8e-5,9.9e-5): m=max(m,(ratio(M0,M(z,a,c))).max())
a2=q0/3*rng.uniform(.01,1,500); m2=max((ratio(M(q0,a2,c[:500]),M(z,a2,c[:500]))).max() for z in (1e-6,2e-5,5e-5,8e-5)); print('RESULT below: M(1e-4)/M(q) <= %.4f for a>=q0/3 (allowed: factor printed by p2_steps.py below), up to %.3f for a<q0/3 (strip)'%(m,m2),'OK' if m<1.0125 else 'FAIL')
from p1_errors import Sys,Env,large_q; import p1_errors; cap={}; p1_errors.hs_region=lambda sy,rl,E,r,U,r2,U2: cap.update(r=r,U=U) or 1.
sy=Sys(); ev=Env(sy,.5); large_q(sy,None,ev,32.); bad=0; w1=0
for q in (32.,33.,40.,55.,90.,200.,700.):
    a=rng.uniform(0,60,800); a[::2]=np.abs(2*q/3*(1+.2*rng.normal(size=400))); a=np.minimum(a,71.9); c=np.where(rng.random(800)<.6,np.minimum(1,-1+rng.exponential(.2,800)),rng.uniform(-1,1,800)); Mi=np.linalg.inv(M(q,a,c)); j=np.searchsorted(cap['r'],a)-1; u=cap['U'][j]
    for g in ([0,1],[2],[3],[4,5]): B=np.trace(Mi[:,g][:,:,g],axis1=1,axis2=2)/np.array([sum(u[n,k] for k in g) for n in range(800)]); w1=max(w1,B.max())
print('RESULT above 32, program 1: largest raw weight/bound %.4f'%w1,'OK' if w1<=1+1e-6 else 'FAIL','MB %.0f'%(resource.getrusage(0).ru_maxrss/1e6))
