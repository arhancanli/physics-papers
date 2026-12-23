"""Test 5b: energies of small rings of blocks with random complex hops: Propositions 10.4 and 10.5, exact diagonalisation in all sectors.
The period bound is a weak test: with so few blocks the bound is mostly empty.  Controls: free electrons (printed), blocks with an odd lowest level.
RESULT ok only if there is no violation and the control fails."""
import numpy as np, resource, sys, math, itertools
import functools
print=functools.partial(print,flush=True)
rng=np.random.default_rng(7)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>580: print("STOP memory",m); sys.exit(1)
    return m
def secq(h,n):                         # second quantisation of a one-particle matrix in the n-particle sector
    M=h.shape[0]; st=[s for s in range(1<<M) if bin(s).count("1")==n]; ix={s:i for i,s in enumerate(st)}
    A=np.zeros((len(st),)*2,complex)
    for i,s in enumerate(st):
        for q in range(M):
            if not s>>q&1: continue
            s1=s^(1<<q); g1=bin(s&((1<<q)-1)).count("1")
            for p in range(M):
                if h[p,q]==0 or s1>>p&1: continue
                g2=bin(s1&((1<<p)-1)).count("1"); A[ix[s1|(1<<p)],i]+=h[p,q]*(-1)**(g1+g2)
    return A,st
def EN(L,e,t,seam):                    # e[B]=(e0,eu,ed,e2); t[b,s] hop b->b+1; min over sectors for every N
    up=[];dn=[]
    for s in range(2):
        h=np.zeros((L,L),complex)
        for b in range(L):
            z=t[b,s]*(seam if b==L-1 else 1); h[b,(b+1)%L]-=z; h[(b+1)%L,b]-=np.conj(z)
        (up,dn)[s].extend(secq(h,n) for n in range(L+1))
    E=np.full(2*L+1,np.inf)
    for a in range(L+1):
        A,sa=up[a]; oa=np.array([[x>>B&1 for B in range(L)] for x in sa])
        for b in range(L+1):
            C,sb=dn[b]; ob=np.array([[x>>B&1 for B in range(L)] for x in sb])
            diag=np.zeros((len(sa),len(sb)))
            for B in range(L):
                u=oa[:,B][:,None]; d=ob[:,B][None,:]
                diag+=e[B][0]*(1-u)*(1-d)+e[B][1]*u*(1-d)+e[B][2]*(1-u)*d+e[B][3]*u*d
            H=np.kron(A,np.eye(len(sb)))+np.kron(np.eye(len(sa)),C)+np.diag(diag.ravel())
            E[a+b]=min(E[a+b],np.linalg.eigvalsh(H)[0])
    return E
def bound(L,n,W,Dl,D0,canon):
    best=np.inf
    for beta in np.geomspace(1,1e9,600)/Dl:
        Db=Dl-(n*math.log(D0)/(2*beta) if canon else math.log(D0/2)/beta)
        if Db<=2*W: continue
        z=2*W/Db; S=beta*n*W*z**(L-1)/(L*(1-z)); s=0.
        if canon:
            p=math.sqrt(Db*(Db-2*W)/2); rho=2*W*Db/(Db*Db-p*p); s=n*math.exp(-beta*Db)+.5*n*beta*W*math.exp(-p*beta)*rho/(1-rho)
        if S>1 or s>1: continue
        g=math.exp(2*S)*math.cosh(s)/math.cos(s)-1
        if g<1: best=min(best,(n*math.log(D0)-math.log(1-g))/beta)
    cnt[0]+=best<np.inf; cnt[1]+=1
    return best
cnt=[0,0]
tot=0;badA=badB=bada=0;mA=np.inf;ma=np.inf;rB=0
for L,ncase in [(3,60),(4,40),(5,10)]:
    for it in range(ncase):
        Dl=1.; common=it%2; e=[]
        for B in range(L):
            mu=0. if common else rng.normal()*.6; e0,e2=0.,2*mu
            x=Dl+(e0+e2)/2; e.append((e0,x+rng.random()*(it%3),x+rng.random()*(it%3),e2))
        t=(rng.normal(size=(L,2))+1j*rng.normal(size=(L,2))); n_=np.abs(t).sum(1); W=max(n_[b]+n_[b-1] for b in range(L))
        t*=rng.uniform(.1,.49)*Dl/W; n_=np.abs(t).sum(1); W=max(n_[b]+n_[b-1] for b in range(L))
        m=math.sqrt(Dl*(Dl-2*W)); Ep=EN(L,e,t,1); Em=EN(L,e,t,-1); tot+=1
        for N in range(1,2*L,2):
            g=2*Ep[N]-Ep[N-1]-Ep[N+1]-2*m; mA=min(mA,g); badA+=g<-1e-9
        if common:
            g=Ep[1::2].min()-Ep.min()-m; ma=min(ma,g); bada+=g<-1e-9
            r=abs(Ep.min()-Em.min())/bound(L,L,W,Dl,4,False); rB=max(rB,r); badB+=r>1
        bd=bound(L,L,W,Dl,4,True)
        for N in range(0,2*L+1,2):
            r=abs(Ep[N]-Em[N])/bd; rB=max(rB,r); badB+=r>1
print(f"3 random rings L=3,4,5: {tot} cases; pair binding at every odd N: violations {badA}, smallest margin {mA:.4f}; (a): violations {bada}, margin {ma:.4f}; (b) full and every even N: violations {badB}, largest ratio {rB:.2e}; bound finite in {cnt[0]} of {cnt[1]} (else empty)"); cnt=[0,0]
# decay with L at generic flux, attractive sites, Delta=1, t=.05 (W=.2, zeta=.4), all N
print("4 decay: |E_N(phi+2pi)-E_N(phi)| at phi/2=0.7 (phase per electron), t=.05, zeta=.4; free electrons t=.05 at half filling as control")
for L in (3,4,5,6):
    t=np.full((L,2),.05+0j); t[L-1]*=np.exp(.7j); e=[(0.,1.,1.,0.)]*L
    Ep=EN(L,e,t,1); Em=EN(L,e,t,-1); f=[(0.,0.,0.,0.)]*L; Fp=EN(L,f,t,1); Fm=EN(L,f,t,-1); h=L if L%2==0 else L-1
    print("  L",L," even N: "," ".join(f"N={N}:{Em[N]-Ep[N]:+.2e}" for N in range(2,2*L,2)),f" full {Em.min()-Ep.min():+.2e}  | odd N={h+1}: {Em[h+1]-Ep[h+1]:+.2e} | free N={h}: {Fm[h]-Fp[h]:+.2e}")
# control: lowest level odd
v=0;w=0
for it in range(20):
    L=3; t=(rng.normal(size=(L,2))+1j*rng.normal(size=(L,2))); n_=np.abs(t).sum(1); t*=.3/max(n_[b]+n_[b-1] for b in range(L))
    Ep=EN(L,[(1.,0.,0.,1.)]*L,t,1); m=math.sqrt(.4); v+=Ep[1::2].min()-Ep.min()<m; w+=any(2*Ep[N]-Ep[N-1]-Ep[N+1]<2*m for N in (1,3,5))
print(f"5 CONTROL odd kernel, L=3: (a) violated in {v} of 20, pair binding violated in {w} of 20")
# two orbitals per block, general one-body hops with spin flips, L=3 blocks
bad=0;mg=np.inf;bb=0;rr=0
sect=[[s for s in range(16) if bin(s).count('1')==n] for n in range(5)]
def blockterm(kn,B):                  # local even operator on modes 4B..4B+3 : list of (n, matrix)
    return kn
for it in range(6):
    Dl=1.; kn=[]
    for n in range(5):
        d=len(sect[n]); x=rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)); x=(x+x.conj().T)/4; kn.append(x-np.eye(d)*np.linalg.eigvalsh(x)[0])
    lev=[0,0,rng.normal()*.5,0,rng.normal()*.5]
    for n in (2,4): kn[n]=kn[n]+lev[n]*np.eye(len(sect[n]))
    for n in (1,3): kn[n]=kn[n]+np.eye(4)*(Dl+(lev[n-1]+lev[n+1])/2)
    ts=[rng.normal(size=(4,4))+1j*rng.normal(size=(4,4)) for _ in range(3)]
    nn=[np.linalg.svd(x,compute_uv=False).sum() for x in ts]; W0=max(nn[b]+nn[b-1] for b in range(3)); f=rng.uniform(.2,.45)*Dl/W0
    ts=[x*f for x in ts]; W=W0*f; res=[]
    for seam in (1,-1):
        h=np.zeros((12,12),complex)
        for b in range(3):
            z=ts[b]*(seam if b==2 else 1); a=(b+1)%3; h[4*b:4*b+4,4*a:4*a+4]-=z; h[4*a:4*a+4,4*b:4*b+4]-=z.conj().T
        E=[]
        for N in range(13):
            A,st=secq(h,N); ix={s:i for i,s in enumerate(st)}
            for i,s in enumerate(st):
                for B in range(3):
                    loc=s>>(4*B)&15; n=bin(loc).count('1'); j=sect[n].index(loc)
                    for q,l2 in enumerate(sect[n]):      # local number conserving, even: no string from other blocks
                        A[ix[s^(loc<<4*B)|(l2<<4*B)],i]+=kn[n][q,j]
            E.append(np.linalg.eigvalsh(A)[0])
        res.append(E)
    m=math.sqrt(Dl*(Dl-2*W)); bd=bound(3,3,W,Dl,16,True)
    for N in range(1,12,2): g=2*res[0][N]-res[0][N-1]-res[0][N+1]-2*m; mg=min(mg,g); bad+=g<-1e-9
    for N in range(0,13,2): r=abs(res[0][N]-res[1][N])/bd; rr=max(rr,r); bb+=r>1
    mem()
print(f"6 two orbitals, spin-flip hops, 3 blocks, 6 cases, all N: pair binding violations {bad}, margin {mg:.4f}; period violations {bb}, ratio {rr:.2e}, bound finite in {cnt[0]} of {cnt[1]}")
mem(); good=badA==bada==badB==bad==bb==0 and v==w==20
print("RESULT ok" if good else "RESULT FAILED"); sys.exit(0 if good else 1)
