# independent finite-Z check: spin-polarised spherical Hartree-Fock (no relativity), 1s hole minus 2p hole
import numpy as np, sys, resource
from math import factorial
P=10
x,w=np.polynomial.legendre.leggauss(P); Vi=np.linalg.inv(np.polynomial.legendre.legvander(x,P-1)); C=np.zeros((P,P))
for j in range(P):
    c=np.zeros(j+1); c[j]=1; C[:,j]=np.polynomial.legendre.legval(x,np.polynomial.legendre.legint(c,lbnd=-1))
C=C@Vi
def tj2(a,k,b):
    J=a+k+b
    if J%2 or k<abs(a-b) or k>a+b: return 0.
    g=J//2; F=factorial
    return F(J-2*a)*F(J-2*k)*F(J-2*b)/F(J+1)*(F(g)/(F(g-a)*F(g-k)*F(g-b)))**2
class Atom:
    def __init__(s,Z,nb=24,zmin=.45,zmax=4.):
        s.Z=Z; ed=np.concatenate([[0],np.geomspace(1e-4/Z,70,75)]); s.h=np.diff(ed)/2; s.r=(ed[:-1,None]+s.h[:,None]*(x+1)).ravel(); s.W=(s.h[:,None]*w).ravel()
        r=s.r; s.z=np.geomspace(zmin,zmax*Z,nb); s.B={};s.D={};s.S={};s.H={};s.X={}
        for l in range(4):
            b=r[:,None]**(l+1)*np.exp(-np.outer(r,s.z)); n=np.sqrt(s.W@b**2); b/=n; d=b*((l+1)/r[:,None]-s.z)
            s.B[l]=b;s.D[l]=d; wb=s.W[:,None]*b; s.S[l]=b.T@wb
            s.H[l]=.5*(d.T@(s.W[:,None]*d)+l*(l+1)*(b/r[:,None]**2).T@wb)-Z*(b/r[:,None]).T@wb
            e,v=np.linalg.eigh(s.S[l]); k=e>1e-11; s.X[l]=v[:,k]/np.sqrt(e[k])
    def cum(s,g):
        q=g.reshape(len(s.h),P,-1); loc=np.einsum('ab,ibk->iak',C,q)*s.h[:,None,None]; tot=np.einsum('b,ibk->ik',w,q)*s.h[:,None]
        a=np.concatenate([np.zeros((1,tot.shape[1])),np.cumsum(tot,0)]); return (a[:-1,None,:]+loc).reshape(g.shape),a[-1]
    def Y(s,k,g):
        g=g.reshape(len(s.r),-1); r=s.r[:,None]; a,_=s.cum(g*r**k); b,t=s.cum(g/r**(k+1)); return a/r**(k+1)+r**k*(t-b)
    def eig(s,l,F): 
        X=s.X[l]; e,v=np.linalg.eigh(X.T@F@X); return e,X@v
    def scf(s,occ,start=None,it=400):   # occ[(l,spin)] = list of occupations per m
        Z=s.Z
        if start is None:
            V0=(Z-1)*(1-1/(1+ (np.exp(np.minimum(s.r/.8,300))-1)*Z**.4*.8))/s.r
            orb={k:s.eig(k[0],s.H[k[0]]+s.B[k[0]].T@(s.W[:,None]*V0[:,None]*s.B[k[0]]))[1] for k in occ}
        else: orb=start
        Fo=None; Eo=0; errs=[];Fs=[]
        for t in range(it):
            Pn={k:s.B[k[0]]@orb[k][:,:len(o)] for k,o in occ.items()}
            rho=sum((2*k[0]+1)*(Pn[k]**2@np.array(o)) for k,o in occ.items()); VH=s.Y(0,rho)[:,0]
            F={};E=0;err=[]
            for (l,sp),o in occ.items():
                b=s.B[l]; J=b.T@((s.W*VH)[:,None]*b); K=np.zeros_like(J)
                for (l2,s2),o2 in occ.items():
                    if s2!=sp: continue
                    for i,f in enumerate(o2):
                        if f==0: continue
                        p=Pn[(l2,s2)][:,i:i+1]
                        for k in range(abs(l-l2),l+l2+1,2):
                            K+=f*(2*l2+1)*tj2(l,k,l2)*(b*p).T@(s.W[:,None]*s.Y(k,b*p))
                c=orb[(l,sp)][:,:len(o)]; D=(c*np.array(o))@c.T; F[(l,sp)]=s.H[l]+J-K; E+=(2*l+1)*np.sum(D*(s.H[l]+.5*(J-K)))
                S=s.S[l];X=s.X[l]; err.append((X.T@(F[(l,sp)]@D@S-S@D@F[(l,sp)])@X).ravel())
            ev=np.concatenate(err); errs.append(ev);Fs.append(F); errs=errs[-8:];Fs=Fs[-8:]
            m=len(errs); 
            if abs(E-Eo)<1e-9*abs(E) and np.abs(ev).max()<1e-3*Z: break
            Eo=E; A=-np.ones((m+1,m+1));A[m,m]=0; A[:m,:m]=[[a@b_ for b_ in errs] for a in errs]; sc=A[:m,:m].max(); A[:m,:m]/=sc
            co=np.linalg.lstsq(A,np.r_[np.zeros(m),-1],rcond=1e-14)[0][:m]
            G={k:sum(co[i]*Fs[i][k] for i in range(m)) for k in F}
            orb={k:s.eig(k[0],G[k])[1] for k in occ}
        s.eps={k:s.eig(k[0],F[k])[0] for k in occ}; s.orb=orb; s.VH=VH; s.rho=rho; s.it=t
        T=sum((2*k[0]+1)*sum(o[i]*(.5*np.sum(s.W*((s.D[k[0]]@orb[k][:,i])**2+k[0]*(k[0]+1)*(Pn[k][:,i]/s.r)**2))) for i in range(len(o))) for k,o in occ.items())
        s.vir=E/T
        return E
cf={10:{0:'22',1:'6'},18:{0:'222',1:'66'},20:{0:'2222',1:'66'},29:{0:'2221',1:'66',2:'a'},42:{0:'22221',1:'666',2:'a5'},47:{0:'22221',1:'666',2:'aa'},24:{0:'2221',1:'66',2:'5'},30:{0:'2222',1:'66',2:'a'},36:{0:'2222',1:'666',2:'a'},54:{0:'22222',1:'6666',2:'aa'},80:{0:'222222',1:'66666'[:4],2:'aaa',3:'e'}}
def occs(Z):
    o={}
    for l,t in cf[Z].items():
        u=[];d=[]
        for ch in t:
            n={'a':10,'e':14}.get(ch) or int(ch); m=2*l+1; u.append(min(n,m)/m); d.append(max(0,n-m)/m)
        o[(l,0)]=u; o[(l,1)]=[y for y in d if y>0]
    return o
for Z in map(int,sys.argv[1].split(',')):
    A=Atom(Z,26 if Z<60 else 30); o=occs(Z); N=sum((2*k[0]+1)*sum(v) for k,v in o.items()); assert abs(N-Z)<1e-9,(Z,N)
    E=A.scf(o); vir=A.vir; it=A.it; fro=A.eps[(1,1)][0]-A.eps[(0,1)][0]; st=dict(A.orb)
    ok=dict(o); ok[(0,1)]=[0.]+o[(0,1)][1:]; EK=A.scf(ok,st); 
    ol=dict(o); ol[(1,1)]=[2/3]+o[(1,1)][1:]; EL=A.scf(ol,st); p=(A.B[1]@A.orb[(1,1)][:,0])**2; F0=np.sum(A.W*p*A.Y(0,p)[:,0]);F2=np.sum(A.W*p*A.Y(2,p)[:,0]); EL-=(F0-F2/5)/3
    s=lambda om:(4/3)*(3/8*Z*Z-om)/Z
    print(f"Z {Z} E {E:.4f} E/T {vir:.6f} it {it} frozen s {s(fro):.4f} relaxed omega {EK-EL:.4f} hartree s {s(EK-EL):.4f}",flush=True)
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
