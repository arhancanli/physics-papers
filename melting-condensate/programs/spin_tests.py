# Floating-point tests of Sections 3 and 4 on small systems: Gaussian domination, infrared bound, double commutators, |e_3|<=min(e_1,e_2), the hot inequalities.
import numpy as np, itertools, math, sys
from numpy.linalg import matrix_power as mp
rng=np.random.default_rng(5); s3=math.sqrt(3); bad=0
def ops(su3,n):
    d=6 if su3 else 4; Sp=np.zeros((d,d)); Sp[1,0]=Sp[3,2]=s3; Sp[2,1]=2; Z=np.zeros((d,d)); Z[:4,:4]=np.diag([-1.5,-.5,.5,1.5])
    def site(A,i):
        r=np.eye(1)
        for j in range(n): r=np.kron(r,A if j==i else np.eye(d))
        return r
    return [site(Sp,i) for i in range(n)],[site(Z,i) for i in range(n)]
def ln(A): e=np.linalg.eigvalsh(A); return np.log(np.exp(e-e[-1]).sum())+e[-1]
for su3 in (False,True):
    name='SU(3)' if su3 else 'U(3)'; P,Z3=ops(su3,4); X1=[(p+p.T)/2 for p in P]; A=[(p-p.T)/2 for p in P]              # S2=-iA
    XY=[.5*(P[i]@P[(i+1)%4].T+P[i].T@P[(i+1)%4]) for i in range(4)]; H=sum(XY); worst=-9; ratio=0
    for t in range(6 if su3 else 40):                               # (4.2): ln Z(u) <= ln Z(0) for sources in both components
        K=np.exp(rng.uniform(-2,.7)); eta=rng.choice([0,.3]); u=rng.normal(size=4)*np.exp(rng.uniform(-2,.5)); X=K*H+eta*sum(X1); z=ln(X)
        for comp in ((0,1) if not su3 or t<2 else (0,)):
            B=sum(u[i]*(X1[i]-X1[(i+1)%4]) for i in range(4)) if comp==0 else -1j*sum(u[i]*(A[i]-A[(i+1)%4]) for i in range(4))
            r=(ln(X+K*B)-z)/(K*np.sum(u*u)/2); ratio=max(ratio,r)
    bad+=ratio>1; print(name,'ring of 4, Gaussian domination: largest used part of the bound %.4f (allowed 1)'%ratio,flush=True)
    for K,eta in ((.3,.05),(1.,.1),(3.,.05)):                       # (4.3)-(4.5)
        e,V=np.linalg.eigh(K*H+eta*sum(X1)); e-=e.max(); p=np.exp(e); p/=p.sum(); de=e[:,None]-e[None,:]; T=lambda M:V.T@M@V
        av=lambda M:(p*np.einsum('ij,ij->j',V,M@V)).sum(); e1=av(X1[0]@X1[1]); e2=av(XY[0])-e1; e3=av(Z3[0]@Z3[1])
        with np.errstate(all='ignore'): Dk=np.where(abs(de)>1e-9,(p[:,None]-p[None,:])/de,p[:,None])
        out=[]
        for k in (1,2):
            f=np.cos(2*np.pi*k*np.arange(4)/4); M=T(sum(a*x for a,x in zip(f,X1)))**2; nf=np.sum(f*f); cp=np.cos(np.pi*k/2)
            b=(Dk*M).sum()/nf; g=((p[:,None]+p[None,:])/2*M).sum()/nf; c=((p[:,None]-p[None,:])*de*M).sum()/nf
            out+=[b*K*2*(1-cp),g/(b+c/12),g/(b+.5*math.sqrt(b*c)),c/(2*K*(e2-cp*e3))]
        ok=max(out[0],out[1],out[2],out[4],out[5],out[6])<=1+1e-9 and abs(out[3]-1)<1e-6 and abs(out[7]-1)<1e-6 and abs(e3)<=min(e1,e2)+1e-12; bad+=not ok
        print('  K',K,'eta',eta,'e1 %.4f e2 %.4f e3 %.4f'%(e1,e2,e3),'| (4.3), both parts of (4.4), commutator/formula, for two momenta:',' '.join('%.4f'%x for x in out),'ok' if ok else 'FAIL',flush=True)
    del P,Z3,X1,A,XY,H
for su3,c in ((True,1.7),(False,2.5)):                              # hot inequality with different couplings and fields on clusters of 2 and 3 sites
    for n,trials in ((2,400),(3,40 if su3 else 150)):
        P,_=ops(su3,n); X=[.5*(p+p.T) for p in P]; pr=list(itertools.combinations(range(n),2)); B=[.5*(P[i]@P[j].T+P[i].T@P[j]) for i,j in pr]; r=0
        for t in range(trials):
            K=np.exp(rng.uniform(-4,1))*rng.random(len(pr)); eta=np.exp(rng.uniform(-4,1))*rng.random(n)
            e,V=np.linalg.eigh(sum(k*b for k,b in zip(K,B))+sum(a*x for a,x in zip(eta,X))); p=np.exp(e-e.max()); p/=p.sum()
            M=[(p*np.einsum('ij,ij->j',V,x@V)).sum() for x in X]
            for x in range(n): r=max(r,M[x]/(c*(eta[x]/2+sum(K[q]*M[i+j-x]/2 for q,(i,j) in enumerate(pr) if x in (i,j)))))
        bad+=r>1; print('SU(3)' if su3 else 'U(3)','sites',n,'hot inequality of Section 3.3: largest ratio %.5f (allowed 1)'%r,flush=True)
sp,_=ops(False,4); w=(1,1/3,1/12,1/36); r=0                          # Theorem 1.1 on a ring of 4 columns with N_t slices, two neighbours instead of six
for t in range(14):
    N=int(rng.choice([4,6,8])); kap=rng.uniform(.05,.95)/(2.5*N/3); m=10**rng.uniform(-3,.5)
    def V(par):
        A=[sp[i] if (i+par)%2==0 else sp[i].T for i in range(4)]; B=np.eye(256)
        for i in range(4): Q=A[i]@A[(i+1)%4]; B=B@(np.eye(256)+w[1]*kap*Q+w[2]*kap**2*Q@Q+w[3]*kap**3*Q@Q@Q)
        for i in range(4): B=B@(np.eye(256)+m*A[i]+m*m/2*A[i]@A[i]+m**3/6*A[i]@A[i]@A[i])
        return B,A[0]
    V0,l0=V(0); V1,_=V(1); T=mp(V0@V1,N//2); M=np.trace(l0@T)/np.trace(T); r=max(r,M/(2.5*(kap/3*N*M+N/2*m)))
bad+=r>1; print('U(3) with N_t slices, ring of 4 columns: largest ratio %.5f (allowed 1)'%r)
print('RESULT spin tests','PASS' if not bad else 'FAIL'); sys.exit(int(bad>0))
