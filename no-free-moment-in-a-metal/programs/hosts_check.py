# Numerical renormalisation (labels: charge, 2Sz) and test of the slow-field lemma, on other lattices.
# densities of cubic lattices in three and four dimensions from Fourier integrals of Bessel functions. Arguments: lemma or nrg
import numpy as np, resource, mpmath as mp
from scipy.special import j0
from scipy.linalg import solve_banded
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: raise SystemExit(f"STOP {m:.0f} MB")
    return m
def dens(d,tmax=600.,dt=.05):
    t=np.arange(0,tmax,dt)+dt/2; w=j0(2*t)**d*np.exp(-(t/(tmax/3))**4)*dt/np.pi
    def rho(E):
        E=np.atleast_1d(E); return np.concatenate([np.cos(np.outer(x,t))@w for x in np.array_split(E,max(1,len(E)//40))])
    return rho
def wilson(rho,lo,hi,N,Lam=3.):
    # logarithmic bins on both sides of E_F=0; star -> chain by Lanczos with 150 digits
    mp.mp.dps=150; x,w=np.polynomial.legendre.leggauss(6); E=[];W=[]
    for sg,top in ((1,hi),(-1,-lo)):
        for k in range(N+6):
            a,b=top*Lam**-(k+1),top*Lam**-k; e=(a+b)/2+(b-a)/2*x; r=np.maximum(rho(sg*e),0)*w*(b-a)/2; W.append(r.sum()); E.append(sg*(r@e)/r.sum() if r.sum()>0 else sg*(a+b)/2)
    W=[mp.mpf(v) for v in W]; q0=mp.fsum(W); W=[v/q0 for v in W]; E=[mp.mpf(v) for v in E]; n=len(E); v=[mp.sqrt(q) for q in W]; old=[mp.mpf(0)]*n; b=mp.mpf(0); A=[];B=[]
    for i in range(N):
        u=[E[j]*v[j]-b*old[j] for j in range(n)]; a=sum(u[j]*v[j] for j in range(n)); u=[u[j]-a*v[j] for j in range(n)]; b=mp.sqrt(sum(q*q for q in u)); old=v; v=[q/b for q in u]; A.append(float(a)); B.append(float(b))
    return np.array(A),np.array(B)
cu=np.zeros((4,4));cd=np.zeros((4,4)); cu[0,1]=cu[2,3]=1; cd[0,2]=1; cd[1,3]=-1      # |0>,|u>,|d>,|ud>
nn=np.array([0,1,1,2]); sz=np.array([0,1,-1,0]); P4=np.diag([1.,-1,-1,1])
def nrg(A,B,J,keep,b=1e-6):                                        # b = field on the impurity spin; chi_loc = <S^z>/b includes the high energies
    S=np.diag([.5,-.5]); Sp=np.array([[0,1],[0,0]],float); k=np.kron
    H=J*(k(S,(cu.T@cu-cd.T@cd)/2)+.5*k(Sp,cd.T@cu)+.5*k(Sp.T,cu.T@cd))+A[0]*k(np.eye(2),np.diag(nn).astype(float))-b*k(S,np.eye(4))
    Q=np.add.outer([0,0],nn).ravel(); M=np.add.outer([1,-1],sz).ravel(); Sz=k(S,np.eye(4)); fu,fd,P=k(np.eye(2),cu),k(np.eye(2),cd),k(np.eye(2),P4); out=[]
    for n in range(len(A)):
        if n:
            D=len(E); Hm=k(np.diag(E),np.eye(4))+A[n]*k(np.eye(D),np.diag(nn).astype(float))
            for f,c in ((fu,cu),(fd,cd)): X=B[n-1]*k(f.T@P,c); Hm+=X+X.T                      # f_old^+ c_new, c_new carries the parity of the old block
            H=Hm; Sz=k(Sz,np.eye(4)); fu,fd=k(P,cu),k(P,cd); P=k(P,P4); Q=np.add.outer(Q,nn).ravel(); M=np.add.outer(M,sz).ravel()
        D=len(H); E=np.zeros(D); U=np.zeros((D,D)); key=100*Q+M
        for q in np.unique(key): I=np.where(key==q)[0]; e,u=np.linalg.eigh(H[np.ix_(I,I)]); E[I]=e; U[np.ix_(I,I)]=u
        o=np.argsort(E,kind='stable'); c=min(keep,D)
        while c<D and E[o[c]]-E[o[c-1]]<2e-3*B[n]: c-=1                          # never cut through a multiplet
        o=o[:c]; U=U[:,o]; E=E[o]; E=E-E[0]; Q,M=Q[o],M[o]; Sz,fu,fd,P=[U.T@X@U for X in (Sz,fu,fd,P)]
        T=.6*B[n]; p=np.exp(-E/T); s2=Sz**2
        out.append((T,(np.diag(Sz)*p).sum()/p.sum()/b,(s2*np.exp(-np.add.outer(E,E)/(2*T))).sum()/p.sum()/T**2)); peak()
    return out
def show(name,rho,lo,hi,J,N=17,keep=300):
    A,B=wilson(rho,lo,hi,N); o=nrg(A,B,J,keep); pick=o[1::2]
    print(f"{name:42s} J={J:5.1f}"); print("   T        ",' '.join(f"{x[0]:8.1e}" for x in pick)); print("   chi_loc  ",' '.join(f"{x[1]:8.3g}" for x in pick)); print("   C(b/2)b^2",' '.join(f"{x[2]:8.3g}" for x in pick),flush=True)
    return o
# ---- slow-field lemma: packet of a host at E_F, T sum |D_s| t^2/(1+log t)
def chi(x):
    s=np.clip(2*(abs(x)-1),0,1); p=np.exp(-1/np.maximum(1-s,1e-9)); q=np.exp(-1/np.maximum(s,1e-9)); return p/(p+q)
def packet(rho,unit,n=400):
    k=(np.arange(6000)+.5)*np.pi/6000; e=2*np.cos(k); fh=chi(e)*np.sqrt(np.maximum(2*np.sin(k)*rho(unit*e)*unit,0)); g=fh*np.sqrt(2/np.pi)*np.pi/6000
    return np.concatenate([np.sin(np.outer(j+1,k))@g for j in np.array_split(np.arange(n),10)])
def lemma(f,t,N=6000):
    j=np.arange(N); r2=t*t+j*j/4.; R=16*t; L=lambda r:2*np.log(R/np.minimum(r,R)); F=L(np.sqrt(r2)); u=np.where(r2<R*R,2*t/r2,0.); y=np.cosh(np.diff(F)/2)-1
    ff=np.zeros(N); ff[:len(f)]=f; T=1/(4*t); tot=0.
    for n in range(int(3/(2*np.pi*T))+1):
        w=(2*n+1)*np.pi*T; g=[]
        for uu,yy in ((u,y),(np.full(N,u[0]),0*y)):
            ab=np.zeros((3,N),complex); ab[1]=1j*w+uu/2; ab[0,1:]=-(1+yy); ab[2,:-1]=-(1+yy); g.append(ff@solve_banded((1,1),ab,ff))
        tot+=4*T*abs(g[0]-g[1])
    return tot*t*t/(1+np.log(t))
if __name__=="__main__":
    import sys; ok=[]
    r3,r4=dens(3),dens(4)
    if "lemma" in sys.argv:
        for nm,f in (("4-dim. cubic lattice, E_F=2",packet(lambda e:r4(2+e),.9)),("cubic lattice, E_F=3.2",packet(lambda e:r3(3.2+e),.55))):
            v=[lemma(f,t) for t in (8,16,32,64,128)]; print(f"slow fields, {nm:32s} f(0..3)={np.round(f[:4],3)} max_j |f_j| j^5 (j>40) {np.max(abs(f[40:])*np.arange(40,len(f))**5.):.1e}; T sum|D| t^2/(1+log t), t=8..128:",' '.join(f"{x:.4f}" for x in v)); ok.append(v[-1]<=1.05*v[0])
        k=(np.arange(6000)+.5)*np.pi/6000; e=2*np.cos(k); fh=chi(e)*np.sqrt(.2*np.sqrt(abs(e))); f=np.concatenate([np.sin(np.outer(j+1,k))@fh for j in np.array_split(np.arange(3000),60)])*np.sqrt(2/np.pi)*np.pi/6000
        v=[lemma(f,t) for t in (8,16,32,64,128)]; print("control, density vanishing like |E|^(1/2) at E_F:",' '.join(f"{x:.3f}" for x in v),"(must grow)"); ok.append(v[-1]>2*v[0])
    else:
        r=lambda e:r3(1.1+e); a=show("cubic lattice, E_F=1.1",r,-7.1,4.9,4.); ok.append(abs(a[-1][1]/a[9][1]-1)<.1 and a[-1][2]<20)
        r=lambda e:r4(2.+e); a=show("4-dim. cubic lattice, E_F=2",r,-10.,6.,6.); ok.append(abs(a[-1][1]/a[9][1]-1)<.1 and a[-1][2]<20)
        a=show("control J<0, cubic lattice, E_F=1.1",lambda e:r3(1.1+e),-7.1,4.9,-4.); ok.append(a[-1][1]>20*a[9][1])
        a=show("control density |E| (graphene-like)",lambda e:abs(e),-1.,1.,.4); ok.append(a[-1][1]>20*a[9][1])
    print("ALL PASS" if all(ok) else "FAIL",[bool(x) for x in ok],f"peak {peak():.0f} MB"); sys.exit(0 if all(ok) else 1)
