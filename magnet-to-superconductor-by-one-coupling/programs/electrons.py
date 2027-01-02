# The model with explicit electrons (Jordan-Wigner matrices on the whole Fock space), as formula (1) of the paper is written.
# Inequality (4) on one pair of units and on a chain of three; cases in which it must fail. Floating point.
import os
for k in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import numpy as np, scipy.sparse as sp, resource, sys, itertools
from scipy.sparse.csgraph import connected_components
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
def peak(): # stops above 280 MB
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: print("STOP memory",m); sys.exit(3)
    return m
I2=sp.identity(2,format="csr"); Z=sp.csr_matrix(np.diag([1.,-1.])); A=sp.csr_matrix(np.array([[0,1.],[0,0]]))
def ann(n):
    out=[]
    for j in range(n):
        m=sp.identity(1,format="csr")
        for k in range(n): m=sp.kron(m, Z if k<j else (A if k==j else I2),format="csr")
        out.append(m)
    return out
class Sys:
    def __init__(s,n):
        s.n=n; f=ann(4*n); s.f=f; s.Sm=[];s.D=[];s.Nu=[];s.q=[];s.P=[];s.sz=[];s.sp=[]
        for x in range(n):
            cu,cd,du,dd=f[4*x:4*x+4]
            num=[(a.T@a).tocsr() for a in (cu,cd,du,dd)]
            s.Nu.append(num[0]+num[1]+num[2]+num[3]); q=num[0]+num[1]-num[2]-num[3]; s.q.append(q)
            s.sz.append(((num[0]-num[1])-(num[2]-num[3]))*.5)
            s.sp.append((cu.T@cd-du.T@dd).tocsr())          # S+ of c minus S+ of d
            s.D.append((cu.T@dd.T-cd.T@du.T).T.tocsr())      # D
            s.P.append(sp.diags((np.round(q.diagonal()).astype(int)%2==0).astype(float)).tocsr())
    def H(s,edges,Vs,Vc,W,ver,mu=0.,form1=False):
        h=sp.csr_matrix(s.Nu[0].shape); sg=-1. if form1 else 1.
        for x,y in edges:
            b=sg*Vs*(s.sz[x]@s.sz[y]+.5*(s.sp[x]@s.sp[y].T+s.sp[x].T@s.sp[y]))-(Vc/2)*(s.D[x].T@s.D[y]+s.D[y].T@s.D[x])
            if ver=="E": b=s.P[x]@s.P[y]@b
            h=h+b
        for x in range(s.n): h=h+W*(s.q[x]@s.q[x])-mu*s.Nu[x]
        return h.tocsr()
    def obs(s,x,y): return (s.sz[x]@s.sz[y]).tocsr(), (.25*(s.D[x].T@s.D[y]+s.D[x]@s.D[y].T) if x!=y else .25*(s.D[x].T@s.D[x]+s.D[x]@s.D[x].T)).tocsr()
    def gibbs(s,h,ops,Ts):
        h=h.copy(); h.data[abs(h.data)<1e-13]=0; h.eliminate_zeros()
        nc,lab=connected_components(h,directed=False); order=np.argsort(lab,kind="stable"); cnt=np.bincount(lab); ends=np.cumsum(cnt)
        ev=[];vals=[[] for _ in ops]
        for c in range(nc):
            idx=order[ends[c]-cnt[c]:ends[c]]
            if len(idx)==1: e=h[idx[0],idx[0]]*np.ones(1); u=np.ones((1,1))
            else: e,u=np.linalg.eigh(h[idx][:,idx].toarray())
            ev.append(e)
            for k,o in enumerate(ops):
                so=o[idx][:,idx]; vals[k].append(np.einsum("ij,ij->j",u,so@u))
        ev=np.concatenate(ev); vals=[np.concatenate(v) for v in vals]; e0=ev.min(); out=[]
        for T in Ts:
            w=np.exp(-(ev-e0)/T); out.append([float((w*v).sum()/w.sum()) for v in vals])
        return e0,np.array(out)
Ts=[.1,.2,.35,.6,1.,1.7,3.]
graphs={"pair":(2,[(0,1)],{(0,1):1}),"chain":(3,[(0,1),(1,2)],{(0,1):1,(0,2):2}),"triangle":(3,[(0,1),(1,2),(0,2)],{(0,1):1})}
cache={n:Sys(n) for n in (2,3)}
def excess(name,Vs,Vc,W,ver,mu=0.,form2=False):
    """largest value of (weak correlation) - r^d (strong correlation) over T and pairs; ratio at the worst point"""
    n,ed,pairs=graphs[name]; s=cache[n]; ops=[]
    for x,y in pairs: ops+=list(s.obs(x,y))
    _,o=s.gibbs(s.H(ed,Vs,Vc,W,ver,mu,form2),ops,Ts); best=(-9,0,0)
    for k,d in enumerate(pairs.values()):
        spin=(1. if form2 else (-1.)**d)*o[:,2*k]; pair=o[:,2*k+1]
        weak,strong,r=(pair,spin,Vc/Vs) if (Vs>=Vc and mu==0) else (spin,pair,Vs/Vc)
        for i in range(len(Ts)):
            e=weak[i]-r**d*strong[i]
            if e>best[0]: best=(e,weak[i]/(r**d*strong[i]) if r>0 and strong[i]!=0 else 0,Ts[i])
    return best
for g in ("pair","chain"):
    w=max(excess(g,Vs,Vc,W,"E",mu)[0] for Vs,Vc in ((1,.3),(1,.8),(1,1.),(.5,1.)) for W in (0.,.7,-.8) for mu in ((0.,) if Vs>Vc else (0.,.4,1.5)))
    check("version E, %s, 24 cases, T = .1 to 3"%g,w<1e-10,"largest excess %.1e"%w)
w=max(excess("triangle",Vs,Vc,0.,"E",0.,True)[0] for Vs,Vc in ((1,.9),(1,.5),(.5,1.))); check("triangle, form (2)",w<1e-10,"%.1e"%w)
w=excess("triangle",1,.9,0.,"E"); check("control: triangle, H as in (1), must fail",w[0]>.1,"excess %.3f"%w[0])
w=max((excess(g,Vs,Vc,0.,"F") for g in ("pair","chain") for Vs,Vc in ((1,.3),(1,.8),(.3,1),(.8,1))),key=lambda x:x[1]); check("version F, W = 0: no violation seen (not proved)",w[1]<1,"largest ratio to the bound %.5f"%w[1])
w=excess("pair",1,.3,-2.,"F"); check("version F, W = -2, must fail",w[1]>1.001,"ratio to the bound %.5f at T = %.1f"%w[1:])
s=cache[2]; q0,q1=s.q[0].diagonal(),s.q[1].diagonal(); ix=np.where((q0%2==1)&(q1%2==1))[0]
h=s.H([(0,1)],1,.3,0.,"F")[ix][:,ix].toarray(); o=[x[ix][:,ix].toarray() for x in s.obs(0,1)]; w,u=np.linalg.eigh(h)
for T in (.2,1.):
    p=np.exp(-(w-w[0])/T); p/=p.sum(); m=[float(p@np.einsum("ij,ij->j",u,x@u)) for x in o]; a=-m[1]/m[0]; b=np.tanh(.3/4/T)/np.tanh(1/4/T)
    check("two units with odd numbers, T = %.1f"%T,abs(a-b)<1e-9 and a>.3,"ratio %.6f = tanh formula, above .3"%a)
end()
