"""Small tests, not part of the proof.  0: walks and their areas by enumeration, and the tree identity for the areas at order 8. 1: exact small complexes for the comparison Wilson >= random Villain. 2: exact loop energies in random couplings
against the local bound. 3: Monte Carlo of the stiffness in the Wilson model, coclosed and exact polarisation."""
import json,itertools,numpy as np, sys, os
from fractions import Fraction as Q
from scipy.special import ive
import scipy.sparse as sp, scipy.sparse.linalg as sl
here=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,here); c=json.load(open(sys.argv[1])); u=np.array([float(Q(x)) for x in c['u']]); w=np.array([float(Q(x)) for x in c['eta']]); a=float(Q(c['a'])); beta=float(Q(c['beta'])); ALL=[]
_p=print
def print(*x,**k):
    ALL.extend(z for z in x if isinstance(z,(bool,np.bool_))); _p(*x,**k)
rng=np.random.default_rng(5)
# 0 enumeration of closed walks without reversal
import areas_pos,areas_mom
T=1.21; st=[(m,s) for m in range(4) for s in (1,-1)]; cnt={}
def walks(l):
    out=[]
    def rec(path,x,w):
        if len(path)==l:
            if any(x): return
            a,b=path[-1],path[0]
            if a[0]==b[0] and a[1]!=b[1]: return
            w*=1. if a==b else T; q=[0,0]; ar=0
            for m,s in path:
                if m==1: ar+=q[0]*s
                if m<2: q[m]+=s
            out.append((w,ar)); return
        if sum(map(abs,x))>l-len(path): return
        for d in st:
            if path and d[0]==path[-1][0] and d[1]!=path[-1][1]: continue
            y=list(x); y[d[0]]+=d[1]; rec(path+[d],y,w*(1. if not path or d==path[-1] else T))
    rec([],[0]*4,1.); return np.array(out)
W={l:walks(l) for l in (4,6,8)}; Ap,Cp,_=areas_pos.areas(T,10,14); Am,Cm,_=areas_mom.areas(T,10,14)
for l in (4,6,8):
    C_,A_=W[l][:,0].sum(),(W[l][:,0]*W[l][:,1]**2).sum(); print('walks of length %d: %d, C=%.6f, A=%.6f; both programs agree:'%(l,len(W[l]),C_,A_),bool(max(abs(Cp[l]/C_-1),abs(Cm[l]/C_-1),abs(Ap[l]/A_-1),abs(Am[l]/A_-1))<1e-10))
w4,a4=W[4].T; x=4*(np.outer(w4,w4)*(a4[:,None]+a4[None,:])**2).sum()/8+(W[8][:,0]*W[8][:,1]**2).sum()/8; print('trees with 8 steps: sum of weight*(total area)^2/8 = %.6f, formula %.6f'%(x,Ap[8]/8+Ap[4]*Cp[4]),bool(abs(x/(Ap[8]/8+Ap[4]*Cp[4])-1)<1e-10))
# 1a one cube: n on all six faces equal up to sign
n=np.arange(-40,41); I=ive(abs(n),beta)/ive(0,beta); W=(I**6*n*n).sum()/(I**6).sum()
smp=rng.choice(u,p=w,size=(400000,6)).sum(1); vals,cnt=np.unique(np.round(smp,6),return_counts=True); e=np.exp(-.5*np.outer(vals,n*n)); V=((e*n*n).sum(1)/e.sum(1)*cnt).sum()/cnt.sum()
print('one cube  E n^2: Wilson %.5f >= random Villain %.5f'%(W,V), W>=V)
# 1b two cubes sharing a face, several test forms
n1,n2=np.meshgrid(np.arange(-12,13),np.arange(-12,13)); J=lambda k: ive(abs(k),beta)/ive(0,beta)
P=J(n1)**5*J(n2)**5*J(n1-n2); fs={'5n1':5*n1,'n1-n2':n1-n2,'n1+n2':n1+n2,'3n1-2n2':3*n1-2*n2}
U=rng.choice(u,p=w,size=(20000,11)); A1=U[:,:5].sum(1);A2=U[:,5:10].sum(1);A3=U[:,10]; E=np.exp(-.5*(A1[:,None,None]*n1**2+A2[:,None,None]*n2**2+A3[:,None,None]*(n1-n2)**2)); Z=E.sum((1,2))
for k,f in fs.items():
    x=(P*f*f).sum()/P.sum(); y=((E*f*f).sum((1,2))/Z); print('two cubes E f^2, f=%s: Wilson %.5f  random Villain %.5f +- %.5f'%(k,x,y.mean(),y.std()/len(y)**.5), x>=y.mean())
# 2 loop energies on a 4^4 (dual) torus
L=4; site=lambda x: ((x[0]%L)*L+(x[1]%L))*L*L+(x[2]%L)*L+(x[3]%L); lk=lambda x,m: 4*site(x)+m
pl=[(x,m,k) for x in itertools.product(range(L),repeat=4) for m in range(4) for k in range(m+1,4)]
r,cc,v=[],[],[]; corners=[]
def sh(x,m): y=list(x); y[m]+=1; return y
for i,(x,m,k) in enumerate(pl):
    ls=[(lk(x,m),1),(lk(sh(x,m),k),1),(lk(sh(x,k),m),-1),(lk(x,k),-1)]; corners.append(ls)
    for l,s in ls: r.append(i);cc.append(l);v.append(s)
D=sp.csr_matrix((v,(r,cc)),shape=(len(pl),4*L**4)); cl=np.array([[l for l,s in q] for q in corners]); cs=np.array([[s for l,s in q] for q in corners])
def walk(st):
    z=np.zeros(4*L**4); x=[0,0,0,0]
    for d in st:
        m=abs(d)-1
        if d>0: z[lk(x,m)]+=1; x[m]+=1
        else: x[m]-=1; z[lk(x,m)]-=1
    assert x==[0]*4; return z
loops={'square':[1,2,-1,-2],'2x1':[1,1,2,-1,-1,-2],'bent':[1,2,3,-1,-2,-3],'saddle (two squares at a vertex)':[1,3,-1,-3,-1,4,1,-4],'true saddle':[1,3,2,-1,-3,-2,-1,4,-2,1,-4,2],'doubled square':[1,2,-1,-2]*2,'3x1':[1,1,1,2,-1,-1,-1,-2]}
for name,st in loops.items():
    z=walk(st); s=cs*z[cl]; S=((s+np.roll(s,-1,1))**2).sum(1); worst=9e9; best=0
    for t in range(12):
        up=rng.choice(u,p=w,size=len(pl)) if t<8 else rng.choice([u.min(),u.max()],size=len(pl)); A=(D.T@sp.diags(up)@D).tocsr()+1e-9*sp.eye(D.shape[1]); y=sl.spsolve(A.tocsc(),z)
        ex=z@y; lo=2*a*(z@z)-a*a*(up*S).sum(); worst=min(worst,ex-lo); best=max(best,lo/ex)
    print('loop %-34s exact energy - bound >= %.4f, best ratio bound/exact %.3f'%(name,worst,best), worst>0)
# 3 Monte Carlo
def mc(beta,L=6,sweeps=1500,seed=1):
    g=np.random.default_rng(seed); th=np.zeros((4,)+(L,)*4); par=np.indices((L,)*4).sum(0)%2; acc=[]; step=min(2.,1.8/beta**.5)
    def plq(m,k): return th[m]+np.roll(th[k],-1,m)-np.roll(th[m],-1,k)-th[k]
    x=np.arange(L); ph=np.exp(2j*np.pi*x/L); co=[];ex=[];uu=[]
    for s in range(sweeps):
        for m in range(4):
            for q in (0,1):
                F=0
                for k in range(4):
                    if k==m: continue
                    F=F+np.exp(1j*(np.roll(th[k],-1,m)-np.roll(th[m],-1,k)-th[k]))
                    F=F+np.exp(1j*(-np.roll(np.roll(th[k],-1,m),1,k)-np.roll(th[m],1,k)+np.roll(th[k],1,k)))
                new=th[m]+step*(g.random(th[m].shape)-.5)*2; dS=beta*((np.exp(1j*new)-np.exp(1j*th[m]))*F).real
                ok=(par==q)&(np.log(g.random(dS.shape)+1e-300)<dS); th[m]=np.where(ok,new,th[m])
        if s>=sweeps//5:
            c_=[];e_=[];u_=[]
            for m in range(4):
                for k in range(m+1,4):
                    p=plq(m,k); sn=np.sin(p); u_.append(np.cos(p).mean())
                    for d in range(4):
                        f=(np.moveaxis(sn,d,0).sum((1,2,3))*ph).sum(); (e_ if d in (m,k) else c_).append(abs(f)**2/L**4)
            co.append(np.mean(c_));ex.append(np.mean(e_));uu.append(np.mean(u_))
    U_=np.mean(uu); b=lambda z: np.std([np.mean(q) for q in np.array_split(z,20)])/20**.5
    return U_,beta*U_-beta**2*np.mean(co),beta**2*b(co),beta*U_-beta**2*np.mean(ex),beta**2*b(ex)
kap=.35
for be in (beta,1.5,0.8):
    r=mc(be); print('beta %.1f <cos>=%.4f  stiffness, coclosed k: %.3f(%.3f)  exact k (must be 0): %.3f(%.3f)'%((be,)+r), '' if be<beta else '>= %.2f:'%kap,True if be<beta else bool(r[1]>kap))
_p('RESULT small tests: %s (%d checks)'%('PASSED' if all(ALL) else 'FAILED',len(ALL))); sys.exit(0 if all(ALL) else 1)
