# tests_1.py: floating-point tests of the statements of Sections 4.2, 4.3 and of (4.5), (4.6) on 60 rings with couplings of range 1 to 4
# (6 to 10 sites), at D = 1, in random fields and sources. No part of the proof; small systems do not test the induction over scales.
# usage: python3 -I tests_1.py             all statements: no violation may be found
#        python3 -I tests_1.py control     false variants: every one of them must be refuted
import numpy as np, sys
CONTROL = len(sys.argv) > 1 and sys.argv[1] == 'control'
from scipy.sparse.linalg import LinearOperator, eigsh, cg
rng=np.random.default_rng(7)
def bonds_circ(N,R): return [(x,(x+d)%N) for x in range(N) for d in range(1,R+1) if not (2*d==N and x>=N//2)]
class Sys:
    def __init__(s,N,bonds,D,mu,lam):
        s.N=N;s.b=bonds;s.D=D;s.mu=mu;s.lam=lam;n=1<<N;s.n=n
        idx=np.arange(n);s.idx=idx
        s.occ=np.array([(idx>>x)&1 for x in range(N)],dtype=float)
        Z=2*s.occ-1;s.Z=Z
        d=-mu*s.occ.sum(0)
        for x,y in bonds: d=d+0.5*D*Z[x]*Z[y]
        s.d=d
    def H(s,v):
        w=s.d*v
        for x,y in s.b:
            m=s.occ[x]!=s.occ[y]; w=w-np.where(m,v[s.idx^((1<<x)|(1<<y))],0)
        for x in range(s.N): w=w-s.lam*v[s.idx^(1<<x)]
        return w
    def gs(s):
        op=LinearOperator((s.n,s.n),matvec=lambda v:s.H(v.ravel()),dtype=float)
        e,v=eigsh(op,k=1,which='SA',tol=1e-13); v=v[:,0]; v=v*np.sign(v.sum())
        # polish by power steps
        c=np.abs(s.d).max()+len(s.b)+s.N*s.lam
        for _ in range(200): v=c*v-s.H(v); v/=np.linalg.norm(v)
        s.psi=v; s.E=v@s.H(v); return v
    def Sm(s,x,v): # annihilate at x: (S^- v)(t)=v(t+x)
        return np.where(s.occ[x]==0,v[s.idx^(1<<x)],0)
    def Sp(s,x,v): return np.where(s.occ[x]==1,v[s.idx^(1<<x)],0)
    def R(s,x,v): return v[s.idx^(1<<x)]
    def Yr(s,x,v): return s.Sp(x,v)-s.Sm(x,v)   # Y = i*(S^+-S^-): real antisymmetric part
worst={}
def rec(k,v,info=None):
    if k not in worst or v<worst[k][0]: worst[k]=(v,info)
for trial in range(20 if CONTROL else 60):
    N=int(rng.choice([6,8,9,10])); R=int(rng.integers(1,(N-1)//2+1)); z=2*R
    D=1.0; zeta0=rng.uniform(-.95,.95); mu=2*z*zeta0; lam=float(10**rng.uniform(-2,0))*z
    S=Sys(N,bonds_circ(N,R),D,mu,lam); psi=S.gs(); info=(N,R,round(zeta0,2),round(lam/z,3))
    if psi.min()<=0: print("nonpositive",info); continue
    p2=psi**2; m=psi@S.R(0,psi); zeta=(S.Z[0]*p2).sum()
    Yv=[S.Yr(x,psi) for x in range(N)]
    YY=np.array([[Yv[x]@Yv[y] for y in range(N)] for x in range(N)]); np.fill_diagonal(YY,1.0)
    RR=np.array([[S.R(x,psi)@S.R(y,psi) for y in range(N)] for x in range(N)])
    ZZ=np.array([[(S.Z[x]*S.Z[y]*p2).sum() for y in range(N)] for x in range(N)])
    off=~np.eye(N,dtype=bool)
    rec('RR-m2<=YY',(YY-abs(RR-m*m))[off].min(),info); rec('ZZ-z2<=YY',(YY-abs(ZZ-zeta**2))[off].min(),info)
    nb=[y for y in range(1,N) if min(y,N-y)<=R]; tt=np.mean([YY[0,y] for y in nb])
    rec('base m2>=1-z2-3t',m*m-(1-zeta**2-3*tt),info)
    if CONTROL: rec('FALSE base without 3t',m*m-(1-zeta**2),info)
    # zeta_min of classical curve
    from scipy.optimize import brentq
    g=lambda q:z*(q-zeta0)+lam*q/np.sqrt(1-q*q)
    zm=brentq(g,-1+1e-14,1-1e-14); rec('base |z-zmin|',np.sqrt(1.5*tt)-abs(zeta-zm),info)
    # E(f) identity
    f=rng.normal(size=N); v=sum(f[x]*Yv[x] for x in range(N)); Ev=v@S.H(v)-S.E*(v@v)
    rhs=sum((f[x]+f[y])**2*(RR[x,y]-ZZ[x,y]) for x,y in S.b)+(f*f).sum()*(mu*zeta+2*lam*m)
    rec('E(f) identity',-abs(Ev-rhs)/abs(rhs),info)
    # chi row sum
    ys=sum(Yv); op=LinearOperator((S.n,S.n),matvec=lambda w:S.H(w.ravel())-S.E*w.ravel()+100*psi*(psi@w.ravel()),dtype=float)
    x0,_=cg(op,ys,rtol=1e-11,maxiter=4000); rec('chi row',-abs(Yv[0]@x0-m/(2*lam))/(m/(2*lam)),info)
    # proof of Lemma 4.2 with b = 1: <e^{-2sG}> <= exp(-sm+(1+2^(1/2))/2 s^2 T), here for sums over a set of k sites
    rho=np.array([np.where(S.occ[x]==0,psi[S.idx|(1<<x)]/psi,0) for x in range(N)])
    rhm=np.array([np.where(S.occ[x]==1,psi[S.idx&~(1<<x)]/psi,0) for x in range(N)])
    for _ in range(6):
        k=int(rng.integers(1,N+1)); T=list(rng.choice(N,k,replace=False)); YT=YY[np.ix_(T,T)].sum()
        for G,sg in ((rho[T].sum(0),1),(rhm[T].sum(0),-1)):
            for s in 10**rng.uniform(-2,1.0,4):
                lhs=np.log((p2*np.exp(-2*s*G)).sum()); rec('insertion log margin',-s*m*k+(1+2**.5)/2*s*s*(YT+sg*zeta*k)-lhs,info)
                if CONTROL: rec('FALSE insertion with .3 for (1+2^(1/2))/2',-s*m*k+.3*s*s*(YT+sg*zeta*k)-lhs,info)
    # transport: E(v)>=sum_tau psi^2 G_c G_c'|U_c-U_c'|^2 + lam G_c|U_c-u|^2 ; exact formula for <v,Y_b psi>
    u=rng.normal(size=S.n); v=u*psi; Ev=v@S.H(v)-S.E*(v@v)
    ups=np.array([np.where(S.occ[x]==0,u[S.idx|(1<<x)],0) for x in range(N)])
    dirt=0.
    for x,y in S.b: dirt+=(p2*rho[x]*rho[y]*(ups[x]-ups[y])**2).sum()
    for x in range(N): dirt+=lam*(p2*rho[x]*(ups[x]-u)**2).sum()
    rec('E(v) local form',-abs(Ev-dirt)/Ev,info)
    if CONTROL: rec('FALSE energy formula without source',-abs(Ev-(dirt-lam*sum((p2*rho[x]*(ups[x]-u)**2).sum() for x in range(N))))/Ev,info)
    form=sum((p2*rho[x]*(ups[x]-u)).sum() for x in range(N)); rec('Y formula',-abs(form-v@ys)/np.linalg.norm(v)/np.linalg.norm(ys),info)
    # exchange tail
    Ds=2*(2*z+lam)
    for n in (1,2,3):
        vr=8*Ds*n*n; x,y=S.b[int(rng.integers(len(S.b)))]
        mm=(S.occ[x]!=S.occ[y])&(psi[S.idx^((1<<x)|(1<<y))]<=psi/vr); rec('exchange',min(1,32*Ds**2*n**4*4.**-n)-p2[mm].sum(),info)
    # w^2 bound
    c=list(range(max(2,N//2))); M=len(c); wh=rho[c].sum(0)/M; rec('<w^2>',m*m/4+.5*YY[np.ix_(c,c)].sum()/M**2+1/M-(p2*wh**2).sum(),info)
for k,v in worst.items(): print(f"{k:24s} smallest margin {v[0]: .3e}  at {v[1]}")
bad=[k for k,v in worst.items() if v[0]<-1e-6]; true=[k for k in worst if not k.startswith('FALSE')]
if CONTROL:
    f=[k for k in worst if k.startswith('FALSE')]
    print('RESULT CONTROLS REFUTED' if len(f)==3 and all(k in bad for k in f) and not any(k in bad for k in true) else 'RESULT CONTROL SURVIVED (WRONG)')
else: print('RESULT PASS' if not bad else 'RESULT VIOLATION '+str(bad))
