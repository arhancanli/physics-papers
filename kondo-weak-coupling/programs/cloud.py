"""Ground state of the half chain with 7 or 9 sites and the spin (half filling, Lanczos): <S.Q^el>, chi_loc at temperature zero by
conjugate gradients, against the lower bound (20) at T=0: 4 <S^z Q>^2 / <[Q,[H,Q]]>."""
import numpy as np, itertools, resource, sys
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>95: print("STOP memory",m); sys.exit(3)
    return m
def basis(L,N): return [sum(1<<i for i in c) for c in itertools.combinations(range(L),N)]
class M:
    def __init__(s,L):
        s.L=L; a=(L-1)//2; s.Na,s.Nb=a,a+1; s.B={N:basis(L,N) for N in (a,a+1)}; s.ix={N:{x:i for i,x in enumerate(s.B[N])} for N in s.B}
        s.T={}; s.occ={}
        for N in s.B:
            r,c,j_=[],[],[]
            for i,x in enumerate(s.B[N]):
                for j in range(L-1):
                    if ((x>>j)&1)!=((x>>(j+1))&1): r.append(s.ix[N][x^(3<<j)]);c.append(i);j_.append(j)
            s.T[N]=(np.array(r),np.array(c),np.array(j_)); s.occ[N]=np.array([[(x>>j)&1 for j in range(L)] for x in s.B[N]],float)
        # a_0: Nb -> Na (site 0 lowest bit: no sign inside a species)
        s.A=[(s.ix[a][x^1],i) for i,x in enumerate(s.B[a+1]) if x&1]; s.A=(np.array([p for p,_ in s.A]),np.array([q for _,q in s.A]))
    # psi=(X,Y): X impurity up: (up Na, dn Nb); Y impurity down: (up Nb, dn Na)
    def hop(s,X,Nu,Nd,w):
        R=np.zeros_like(X); r,c,j=s.T[Nu]; np.add.at(R,r,-w[j][:,None]*X[c]); r,c,j=s.T[Nd]; Rt=np.zeros_like(X.T); np.add.at(Rt,r,-w[j][:,None]*X.T[c]); return R+Rt.T
    def H(s,p,J,w):
        X,Y=p; a,b=s.Na,s.Nb; nu,nd=s.occ,s.occ
        dX=(J/4)*(s.occ[a][:,0][:,None]-s.occ[b][:,0][None,:]); dY=-(J/4)*(s.occ[b][:,0][:,None]-s.occ[a][:,0][None,:])
        RX=s.hop(X,a,b,w)+dX*X; RY=s.hop(Y,b,a,w)+dY*Y
        # flips, sign made negative by the rotation of S about z: ground state positive in the right gauge
        p_,q_=s.A
        # up index: Nb row q -> Na row p ; dn index: Na col p -> Nb col q
        RX[np.ix_(p_,q_)]+= s.sg*(J/2)*Y[np.ix_(q_,p_)]; RY[np.ix_(q_,p_)]+= s.sg*(J/2)*X[np.ix_(p_,q_)]
        return RX,RY
dot=lambda p,q: float((p[0]*q[0]).sum()+(p[1]*q[1]).sum())
def lan(f,p,k=140):
    v=[p[0]/np.sqrt(dot(p,p)),p[1]/np.sqrt(dot(p,p))]
    for restart in range(3):
        al,be=[],[]; u=(v[0]*0,v[1]*0); w=(v[0].copy(),v[1].copy()); vv=w
        for pas in (0,1):
            u=(v[0]*0,v[1]*0); w=(v[0].copy(),v[1].copy())
            if pas: R=[0*v[0],0*v[1]]
            for i in range(k if not pas else len(c)):
                if pas: R[0]+=c[i]*w[0]; R[1]+=c[i]*w[1]
                if pas and i==len(c)-1: break
                z=f(w); 
                if not pas: al.append(dot(w,z))
                A=al[i]; B=be[i-1] if i else 0.0
                z=(z[0]-A*w[0]-B*u[0], z[1]-A*w[1]-B*u[1])
                if not pas: be.append(np.sqrt(dot(z,z)))
                if be[i]<1e-9: break
                u=w; w=(z[0]/be[i],z[1]/be[i])
            if not pas:
                m=len(al); T=np.diag(al)+np.diag(be[:m-1],1)+np.diag(be[:m-1],-1); e,y=np.linalg.eigh(T); c=y[:,0]; c=c[:m]
        v=R; nn=np.sqrt(dot(v,v)); v=[v[0]/nn,v[1]/nn]
    return e[0],(v[0],v[1])
kap=lambda x: np.where(x<=1,1.0,np.where(x>=2,0.0,0.5*(1+np.cos(np.pi*(np.clip(x,1,2)-1)))))
def go(L,J):
    m=M(L); w=np.ones(L-1); rng=np.random.default_rng(1)
    best=None
    for sg in (1,-1):
        m.sg=sg
        p=(np.abs(rng.normal(size=(len(m.B[m.Na]),len(m.B[m.Nb])))),np.abs(rng.normal(size=(len(m.B[m.Nb]),len(m.B[m.Na])))))
        e,v=lan(lambda q:m.H(q,J,w),p,90)
        if best is None or e<best[0]-1e-7: best=(e,v,sg)
    e,v,sg=best; m.sg=sg; f=lambda q:m.H(q,J,w); z=f(v); res=np.sqrt(max(dot(z,z)-e*e,0))
    b=(0.5*v[0],-0.5*v[1]); ov=dot(b,v); r=(b[0]-ov*v[0],b[1]-ov*v[1]); x=(0*r[0],0*r[1]); q=r; rr=dot(r,r)
    for it in range(600):
        Aq=f(q); Aq=(Aq[0]-e*q[0],Aq[1]-e*q[1]); al=rr/dot(q,Aq); x=(x[0]+al*q[0],x[1]+al*q[1]); r=(r[0]-al*Aq[0],r[1]-al*Aq[1]); n=dot(r,r)
        if n<1e-18: break
        q=(r[0]+n/rr*q[0],r[1]+n/rr*q[1]); rr=n
    chi=2*dot(b,x); out=[]
    for R in (1,2,3,4,5):
        k=kap(np.arange(L)/R); 
        q1=0.5*((m.occ[m.Na]@k)[:,None]-(m.occ[m.Nb]@k)[None,:]); q2=0.5*((m.occ[m.Nb]@k)[:,None]-(m.occ[m.Na]@k)[None,:])
        cl=0.5*float((q1*v[0]**2).sum())-0.5*float((q2*v[1]**2).sum()); a=0.25+cl
        dk=(k[1:]-k[:-1])**2/4; hh=(m.hop(v[0],m.Na,m.Nb,dk),m.hop(v[1],m.Nb,m.Na,dk)); D=-dot(hh,v)   # <[Q,[H,Q]]>
        out.append(f"R={R}: <S.Q^el>={3*cl:+.4f} bound {4*a*a/D:.2f}"); assert D>0 and 4*a*a/D<=chi
    print(f"L={L} J={J}: E={e:.6f} residual {res:.0e} chi_loc(0)={chi:.3f} | "+" | ".join(out)); guard()
for L in (7,9): 
    for J in (0.2,0.5,1.0,2.0): go(L,J)
guard(); print("RESULT OK, memory below 95 MB")
