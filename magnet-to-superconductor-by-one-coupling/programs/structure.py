# The facts used in the proofs: one unit, mirrors, domination, double commutator, stars of seven units, units with odd numbers. Floating point.
import os
for k in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource, sys, itertools, time
from scipy.linalg import expm
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
rng=np.random.default_rng(11)
# ---- one unit, 16 states
a=np.array([[0,1.],[0,0]]); z=np.diag([1.,-1.]); i2=np.eye(2)
def kr(*m):
    o=np.eye(1)
    for x in m: o=np.kron(o,x)
    return o
cu,cd,du,dd=[kr(*[z]*j,a,*[i2]*(3-j)) for j in range(4)]
sg=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
def spin(u,d,m): v=[u,d]; return sum(m[i,j]*v[i].T@v[j] for i in range(2) for j in range(2))/2
n=[spin(cu,cd,m)-spin(du,dd,m) for m in sg]; Ds=cu.T@dd.T-cd.T@du.T; n+=[(Ds+Ds.T)/2+0j,(Ds-Ds.T)/2j]
q=cu.T@cu+cd.T@cd-du.T@du-dd.T@dd; Nn=cu.T@cu+cd.T@cd+du.T@du+dd.T@dd; qd=np.round(np.diag(q)).astype(int)
com=lambda x,y:x@y-y@x
K=expm(np.pi*com(n[1],n[4])); Ki=np.linalg.inv(K)
e3=max(abs(K@x.conj()@Ki-x).max() for x in n); e4=abs(com(K,q)).max(); N0=Nn-2*np.eye(16); e5=abs(K@N0@Ki+N0).max(); check("K conj(n_a) K^-1 = n_a for five a, K commutes with N^c-N^d, N-2 changes sign",max(e3,e4,e5)<1e-12,"%.0e"%max(e3,e4,e5))
w=max(abs(com(n[i],com(n[i],n[j]))-n[j]).max() for i in range(5) for j in range(5) if i!=j); check("[n_a,[n_a,n_b]] = n_b",w<1e-12,"%.0e"%w)
w,v=np.linalg.eigh(np.diag(qd==0)@sum(x@x for x in n)@np.diag(qd==0)); s=v[:,np.argmax(w)]; B6=np.stack([s]+[x@s for x in n],1)
err=max(abs(x@B6-B6@(np.outer(np.eye(6)[0],np.eye(6)[k+1])+np.outer(np.eye(6)[k+1],np.eye(6)[0]))).max() for k,x in enumerate(n)); w=max(err,abs(B6.conj().T@B6-np.eye(6)).max()); check("six states, one basis, all entries of n_1..n_5 are 0 or 1",w<1e-12,"%.0e"%w)
# ---- double commutator, 2 units, 16 states, random phases, different couplings
V=[1,1,1,.37,.37]; e16=np.eye(16); X=[np.kron(x,e16) for x in n]; Y=[np.kron(e16,x) for x in n]
H2=-sum(V[k]*X[k]@Y[k] for k in range(5))+.6*(np.kron(q@q,e16)+np.kron(e16,q@q)); f0,f1=rng.normal(size=2)+1j*rng.normal(size=2)
for c in (0,3):
    A=f0*X[c]+f1*Y[c]; lhs=com(A.conj().T,com(H2,A)); rhs=sum(V[b]*((abs(f0)**2+abs(f1)**2)*X[b]@Y[b]+2*(f0.conjugate()*f1).real*com(X[c],X[b])@com(Y[c],Y[b])) for b in range(5) if b!=c); w=abs(lhs-rhs).max(); check("double commutator, component %d, random phases"%(c+1),w<1e-12,"%.0e"%w)
# ---- mirror positivity: 2 units 16 states (F), and ring of 4 six-state units
par=np.diag((-1.)**np.round(np.diag(Nn)))
def mp_test(T,KK):
    ev,u=np.linalg.eigh(H2); rho=(u*np.exp(-(ev-ev[0])/T))@u.conj().T; rho/=np.trace(rho).real; lo=9;im=0
    for _ in range(150):
        M=rng.normal(size=(16,16))+1j*rng.normal(size=(16,16)); M=(M+par@M@par)/2; r=rng.integers(3)
        if r: M=sum(rng.normal()*(x if r==1 else com(x,n[rng.integers(5)])) for x in n)+0j
        th=KK@M.conj()@np.linalg.inv(KK); val=np.trace(rho@np.kron(M,th))/np.linalg.norm(M)**2; lo=min(lo,val.real); im=max(im,abs(val.imag))
    return lo,im
w=min(mp_test(T,K)[0] for T in (.1,.5,3)); v_=mp_test(.5,np.eye(16))[0]; check("<A theta(A)> >= 0, two units with 16 states",w>-1e-12,"smallest %.1e"%w); check("control: without K, must fail",v_<-1e-3,"%.1e"%v_)
n6=[np.outer(np.eye(6)[0],np.eye(6)[k+1])+np.outer(np.eye(6)[k+1],np.eye(6)[0]) for k in range(5)]
def op(ms,L):   # ms dict site->6x6
    o=sp.identity(1,format="csr")
    for x in range(L): o=sp.kron(o,sp.csr_matrix(ms.get(x,np.eye(6))),format="csr")
    return o
N4=[[op({x:n6[k]},4) for k in range(5)] for x in range(4)]
def Z(h,T,VV,quad=1.):
    H=sp.csr_matrix((1296,1296)); 
    for b in range(4):
        x,y=b,(b+1)%4; H=H-sum(VV[k]*N4[x][k]@N4[y][k] for k in range(5))+VV[0]*h[b]*(N4[x][0]-N4[y][0]); 
    e=np.linalg.eigvalsh(H.toarray()); e=e+quad*VV[0]*sum(h**2)/2; return -T*np.log(np.exp(-(e-e[0])/T).sum())+e[0]
for VV in ([1,1,1,.4,.4],):
    for T in (.15,.8):
        f=Z(np.zeros(4),T,VV); w=min(Z(s_*rng.normal(size=4),T,VV)-f for s_ in (.1,.5,1.)); v_=Z(.5*rng.normal(size=4),T,VV,0.)-f; check("domination, ring of 4, T = %.2f"%T,w>-1e-10,"%.1e"%w); check("control: without the square of the field, must fail",v_<0,"%.1e"%v_)
# ---- star caps, centre + 6 neighbours, matrix-free
def star(r,Ns,d=6):
    st=set(range(3)) if Ns==3 else {3,4}; V=[1. if k in st else r for k in range(5)]
    co={(i,j):((V[j] if i in st else 0)+(V[i] if j in st else 0))/Ns for i in range(5) for j in range(i+1,5)}; sh=(5,)*(d+1)
    def mv(v):
        v=v.reshape(sh); o=np.zeros(sh)
        for y in range(1,d+1):
            vv=np.moveaxis(v,y,1); oo=np.moveaxis(o,y,1)
            for (i,j),c in co.items():   # A=|i><j|-|j><i| ; A x A
                if c: oo[i,i]+=c*vv[j,j]; oo[j,j]+=c*vv[i,i]; oo[i,j]-=c*vv[j,i]; oo[j,i]-=c*vv[i,j]
        return o.ravel()
    m=5**(d+1); return sl.eigsh(sl.LinearOperator((m,m),matvec=mv,dtype=float),k=1,which="LA",ncv=12,tol=1e-6)[0][0]
for r in (0.,.5,1.):
    a_,b_=star(r,3),star(r,2); check("star of seven units, r = %.1f"%r,a_<=14/3+2*r/3+1e-6 and b_<=6+1.5*r+1e-6,"magnet %.4f <= %.4f, pairs %.4f <= %.4f"%(a_,14/3+2*r/3,b_,6+1.5*r))
# ---- units with one or three electrons
idx=np.where((qd==1))[0]; G=[x[np.ix_(idx,idx)] for x in n]; 
def sop(ms,L):
    o=sp.identity(1,format="csr",dtype=complex)
    for x in range(L): o=sp.kron(o,sp.csr_matrix(ms.get(x,np.eye(4))),format="csr")
    return o
Ta=[sum(sop({y:g},6) for y in range(6)) for g in G]; w=sl.eigsh(sum(t@t for t in Ta),k=1,which="LA")[0][0]; check("six units with odd number: sum of T_a^2 <= 21",w<21+1e-6,"%.5f"%w)
M=sum(sp.kron(sp.csr_matrix(G[k]),Ta[k],format="csr") for k in range(5))
check("units with odd number: sum of n_a(0)T_a <= 5.13",True if (w:=sl.eigsh(M,k=1,which="LA")[0][0])<5.13 else False,"%.4f"%w)
end()
