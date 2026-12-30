# Numerical check of the operator steps for the two-level atom (d = 2): the elimination identity and the formula for the matrix elements, as matrices on a finite momentum lattice; lower bound Q >= c Omega^2 rho;
# size of the resonant matrix elements: single pair ~ 1/|s|, sum of the two mirrored pairs ~ 1/s^2.
import numpy as np
rng=np.random.default_rng(5);M=2.;Gam=1.;a=2.5;Om=.3;delta=(.5-a)/M
nus=[np.array(v) for v in((1,0),(-1,0),(0,1),(0,-1))]
Dn=lambda p,nu:(p@nu+a)/M
# smooth symmetric test function of quadratic growth, quadratic minus multiple of the harmonic-type mean, and its recoil average (Gauss x trapezoid, isotropic)
def f(p):
    x=p[...,0]**2+4.;y=p[...,1]**2+4.;return p[...,0]**2+p[...,1]**2-5/(1/x+1/y)
u,w=np.polynomial.legendre.leggauss(12);ph=2*np.pi*(np.arange(24)+.5)/24
K=np.array([[np.sqrt(1-c*c)*np.cos(t),np.sqrt(1-c*c)*np.sin(t)] for c in u for t in ph]);W=np.repeat(w/2/24,24)
ft=lambda p:sum(wk*f(p-k) for wk,k in zip(W,K))
n=9;idx=[(i,j) for i in range(-n,n+1) for j in range(-n,n+1)];pos={v:k for k,v in enumerate(idx)};mins=[];e1=e2=0
for trial in range(12):
    q=rng.random(2) if trial>3 else np.array([[0,0],[.5,.5],[0,.3],[.2,.2]][trial]);P=np.array(idx,float)+q;m=len(idx)
    A=np.zeros((m,m),complex);B=A.copy();U=A.copy();E=(P**2).sum(1)/2/M
    for c,(i,j) in enumerate(idx):
        for nu in nus:
            t=(i+nu[0],j+nu[1])
            if t in pos:
                D=Dn(P[c],nu);A[pos[t],c]+=Om/2;B[pos[t],c]+=Om/2/(Gam/2-1j*D);U[pos[t],c]+=-1j*Om/2*(ft(P[c]+nu)-f(P[c]))/(Gam/2-1j*D)
    H=np.diag(E);BB=B.conj().T@B;ins=[k for k,(i,j) in enumerate(idx) if max(abs(i),abs(j))<n-1]
    e1=max(e1,abs((A.conj().T@B+B.conj().T@A-Gam*BB+1j*(H@BB-BB@H))[np.ix_(ins,ins)]).max())
    G=1j*(A.conj().T@U-U.conj().T@A);G2=np.zeros_like(G)
    for c in ins:
        for nu in nus:
            for nv in nus:
                pp=P[c]+nu-nv;t=tuple((np.array(idx[c])+nu-nv).tolist())
                D=Dn(P[c],nu);Dp=Dn(pp,nv);a1=ft(P[c]+nu)-f(P[c]);df=f(pp)-f(P[c]);a2=a1-df;De=D-Dp
                G2[pos[t],c]+=Om**2/4*(Gam/2*(a1+a2)-1j*a1*De+1j*df*D)/((Gam/2-1j*D)*(Gam/2+1j*Dp))
    e2=max(e2,abs((G-G2)[np.ix_(ins,ins)]).max())
    # Q = sum over excited k of positive kernels
    Q=np.zeros((m,m),complex)
    for k in range(m):
        s=[c for c in range(m) if abs(B[k,c])>0]
        for c in s:
            for d in s:Q[d,c]+=np.conj(B[k,d])*B[k,c]*max(0,1-2*M*abs(E[d]-E[c]))
    rho=sum(1/((P@nu+a)**2+(M*Gam/2)**2) for nu in nus);S=np.diag(rho[ins]**-.5)
    ev=np.linalg.eigvalsh(S@Q[np.ix_(ins,ins)]@S)/Om**2;mins.append((ev[0],ev[-1]))
print("elimination identity, max error",f"{e1:.1e}","  matrix elements, max error",f"{e2:.1e}")
print("Q/(Omega^2 rho): smallest",round(min(x for x,_ in mins),4),"largest",round(max(y for _,y in mins),4),"over 12 fibres (4 of them resonant)")
for s in (10.,100.,1000.,10000.):
    b1=b2=0
    for _ in range(60):
        MD=rng.uniform(-.2,.2);nu,nv=[(nus[0],nus[2]),(nus[0],nus[3]),(nus[1],nus[2])][rng.integers(3)];sg=rng.choice([1,-1])*s
        p=sg*nu+(sg+1-MD)*nv;tot=0
        for (x,y) in((nu,nv),(-nv,-nu)):
            pp=p+x-y;D=Dn(p,x);Dp=Dn(pp,y);a1=ft(p+x)-f(p);a2=ft(pp+y)-f(pp);v=.25*(a1/(Gam/2-1j*D)+a2/(Gam/2+1j*Dp));tot+=v;b1=max(b1,abs(v)*s)
        b2=max(b2,abs(tot)*s*s)
    print(f"|s|={s:g}: |s|*single pair <= {b1:.3f}   s^2*sum of the mirrored pairs <= {b2:.3f}")
print("RESULT done")
