#!/usr/bin/env python3
"""Floating point tests. usage: shapes.py columns|shape|hops
columns: step 1 of Lemma 2 for pairs as spins 1/2 on an OPEN slab of 4 layers x 4 rows: random phases on all bonds, random level shifts eps_x d(layer,row):
         E(A,d) - mean over the rows y of E(0, d(.,y) in every row) >= 0, lowest over all numbers of pairs. CONTROLS THAT MUST FAIL: shifts without the sign eps_x; the repulsion between pairs with the wrong sign.
shape:   Theorem 1(a) for applied fields of ANY shape h(p) on a torus of 4 x 4 cells: gain / London's gain. CONTROLS THAT MUST FAIL: no easy plane (al = 6), bulk detuned.
hops:    inequality (2.4) of the paper: an even and an odd plaquette of electrons (U = 2) joined by one bond; mean of lam T_b divided by lam^2. Bounded if one cell is good. CONTROL: both cells at the flux where a pair breaks: grows like 1/lam."""
import sys, time, resource, itertools
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.optimize import minimize
t0=time.time(); rng=np.random.default_rng(20270102)
def end():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6; print("peak %d MB, %d s%s"%(m,time.time()-t0," STOP" if m>280 else ""))
n=4; site=lambda i,y:(i%n)*n+y%n; ev=np.array([(-1)**(i+y) for i in range(n) for y in range(n)])
def bonds(open_): return [(site(i,y),site(i+1,y)) for i in range(n-open_) for y in range(n)]+[(site(i,y),site(i,y+1)) for i in range(n) for y in range(n)]
class Pairs:
    def __init__(s,B,al,states):
        s.B=B; s.st=states; N=len(states); inv=np.full(1<<16,-1,np.int32); inv[states]=np.arange(N,dtype=np.int32)
        s.z=((states[:,None]>>np.arange(16))&1)-.5; s.d0=al*sum(s.z[:,x]*s.z[:,y] for x,y in B); s.mv=[]
        for x,y in B:
            k=np.where((s.z[:,y]>0)&(s.z[:,x]<0))[0].astype(np.int32); s.mv.append((k,inv[states[k]^(1<<x)^(1<<y)]))
    def low(s,A,d,v0=None):
        D=s.d0+s.z@d; ph=-.5*np.exp(2j*np.asarray(A))
        def mul(v):
            v=v.ravel(); w=D*v.astype(complex)
            for p,(k,l) in zip(ph,s.mv): w[l]+=p*v[k]; w[k]+=np.conj(p)*v[l]
            return w
        e,v=sl.eigsh(sl.LinearOperator((len(D),)*2,matvec=mul,dtype=complex),k=1,which='SA',tol=1e-9,v0=v0,ncv=24); v=v[:,0]
        return e[0],np.array([2*np.real(2j*p*np.vdot(v[l],v[k])) for p,(k,l) in zip(ph,s.mv)]),v,np.array([-2*np.real(p*np.vdot(v[l],v[k])) for p,(k,l) in zip(ph,s.mv)])
def columns():
    allst=np.arange(1<<16); B=bonds(1)
    for name,al,sg,size in (("crystal",.8266,ev,(.3,1.,3.,0.)),("control: shifts without the sign",.8266,np.ones(16),(6.,6.,6.)),("control: wrong sign of the repulsion",-3.,ev,(3.,3.,3.))):
        M=Pairs(B,al,allst); out=[]
        for t,sz in enumerate(size):
            d=rng.normal(size=(n,n))*sz; A=rng.normal(size=len(B))*(.1,.5,2.,0.)[t]
            if t==3: d=np.repeat(rng.normal(size=(n,1)),n,1)+.1*rng.normal(size=(n,n))          # nearly equal rows, no phases: the inequality is nearly an equality
            lhs=M.low(A,d.ravel()*sg)[0]; rhs=np.mean([M.low(np.zeros(len(B)),np.repeat(d[:,y:y+1],n,1).ravel()*sg)[0] for y in range(n)]); out.append(lhs-rhs)
        print("columns %-38s E - mean of the column energies: %s  %s"%(name," ".join("%8.4f"%x for x in out),"holds" if min(out)>-1e-7 else "VIOLATED"),flush=True)
def shape():
    c=np.array([x for x in range(1<<16) if bin(x).count('1')==8]); B=bonds(0); nb=len(B)
    C=np.zeros((16,nb))                                                     # curl on the square (i,y): A1(i,y)+A2(i+1,y)-A1(i,y+1)-A2(i,y)
    for i in range(n):
        for y in range(n): p=site(i,y); C[p,p]+=1; C[p,16+site(i+1,y)]+=1; C[p,site(i,y+1)]-=1; C[p,16+p]-=1
    L=C@C.T; w,V=np.linalg.eigh(L); H=[]
    for k in range(3): h=rng.normal(size=16); h-=h.mean(); H.append(h/abs(h).max())
    h=np.zeros(16); h[0]=1; h[10]=-1; H.append(h)
    for ga in (1.,8.):
        for name,al,det in (("crystal",.8266,0.),("control al=6",6.,0.),("control detuned by 4",.8266,4.)):
            M=Pairs(B,al,c); e0,_,v0,hop=M.low(np.zeros(nb),det*ev)
            if name=="crystal": m2=4*hop.mean()*ga
            lon=lambda h:float(((V.T@h)**2*w/(w+m2)).sum())/(2*ga); r=[]
            for h in H:
                for f in (.05,.4):
                    hh=f*h
                    def F(a): e,cu,_,_=M.low(a,det*ev,v0); b=C@a; return e-e0-(hh@b-b@b/2)/ga, cu-C.T@(hh-b)/ga
                    st=C.T@(V@np.where(w>1e-9,(V.T@hh)/(w+m2),0)); r.append(-minimize(F,st,jac=True,method='BFGS',options=dict(maxiter=12,gtol=1e-6)).fun/lon(hh))
            print("shape g^2 lam^2 J0 = %g, m^2 = %.2f, %-21s gain / London's gain for 4 shapes x 2 strengths: %s [%d s]"%(ga,m2,name," ".join("%.2f"%x for x in r),time.time()-t0),flush=True)
def hops():
    cf=lambda N,k:[sum(1<<i for i in c) for c in itertools.combinations(range(N),k)]
    def one(N,k,ed):
        S=cf(N,k); ix={s:i for i,s in enumerate(S)}; M=sp.lil_matrix((len(S),)*2,dtype=complex)
        for s in S:
            for i,j,a in ed:                                                # a c+_i c_j + h.c.
                if s>>j&1 and not s>>i&1:
                    q=s^(1<<j); sgn=(-1)**(bin(s&((1<<j)-1)).count('1')+bin(q&((1<<i)-1)).count('1')); M[ix[q|1<<i],ix[s]]+=a*sgn
        M=M.tocsr(); return M+M.conj().T
    occ=lambda N,k:np.array([[s>>i&1 for i in range(N)] for s in cf(N,k)],float)
    def parts(N,u,d,ed): A,D=one(N,u,ed),one(N,d,ed); return (sp.kron(A,sp.identity(D.shape[0]))+sp.kron(sp.identity(A.shape[0]),D)).tocsr()
    sq=((0,1),(1,2),(2,3),(3,0)); ring=lambda p,o:[(i+o,j+o,-np.exp(1j*p/4)) for i,j in sq]
    dg=lambda N,u,d,s:(2*(occ(N,u)-.5)@(occ(N,d)-.5).T+(occ(N,u)@s)[:,None]+(occ(N,d)@s)[None,:]).ravel()-s.sum()
    lev=lambda u,d,p,mu:np.linalg.eigvalsh((parts(4,u,d,ring(p,0))+sp.diags(dg(4,u,d,np.full(4,mu)))).toarray())[0]
    mu=(lev(1,1,0,0)-lev(2,2,0,0))/2; e0=lev(2,2,0,mu); x0,x1=.02,.07
    for _ in range(40): xm=(x0+x1)/2; (x0,x1)=((xm,x1) if lev(2,1,xm,mu)>min(lev(2,2,xm,mu),lev(1,1,xm,mu)) else (x0,xm))
    print("hops one plaquette: site energy %.5f, gap at flux 0 %.4f, a pair breaks at flux %.5f"%(mu,lev(2,1,0,mu)-e0,x0)); SEC=[(u,d) for u in range(2,7) for d in range(2,7) if 6<=u+d<=10 and 0<=u-d<=2]
    for name,p1,p2 in (("both cells good",.01,-.015),("one good, one at the breaking flux",.01,x0),("one good, one with half a flux h/e",0.,3.),("CONTROL both at the breaking flux",x0,x0)):
        r=[]
        for lam in (.004,.002,.001):
            best=None; s=np.array([mu]*4+[-mu]*4)
            for u,d in SEC:
                T=parts(8,u,d,[(i,i+4,-(-1.)**i) for i in range(4)]); H=parts(8,u,d,ring(p1,0)+ring(p2,4))+sp.diags(dg(8,u,d,s))+lam*T
                e,v=sl.eigsh(H,k=1,sigma=2*e0-1,which='LM',tol=1e-12) if H.shape[0]<1000 else sl.eigsh(H,k=1,which='SA',tol=1e-11,ncv=40); v=v[:,0]
                if best is None or e[0]<best[0]-1e-12: best=(e[0],np.vdot(v,T@v).real/lam)
            r.append(best[1])
        print("hops %-36s <lam T_b>/lam^2 for lam = .004, .002, .001: %s [%d s]"%(name," ".join("%9.2f"%x for x in r),time.time()-t0),flush=True)
dict(columns=columns,shape=shape,hops=hops)[sys.argv[1]](); end()
