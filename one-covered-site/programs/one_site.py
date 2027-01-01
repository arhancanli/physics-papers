# Numbers for the paper: order of lattice bosons and the chance to know one site from the others.
# Part 1: infinite free chain (hard-core bosons, V = 0, d = 1), exact window laws from determinants.
# Part 2: pairs of sites with hops between all pairs, exact ground state at fixed particle number.
# Part 3: square lattice, V = 0, density 1/2, small tori, exact ground state.
# Part 4: random mixed states, the inequality for two sites, with a control that must fail.
# Python 3 with numpy. Memory below 280 MB (the program stops itself above that).
import numpy as np, itertools, resource, sys
def peak():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return r/1048576. if sys.platform=='darwin' else r/1024.
def guard():
    if peak()>280: print('memory limit reached'); sys.exit(3)
# ---------------------------------------------------------------- part 1
def K(r,rho): return rho if r==0 else np.sin(np.pi*rho*r)/(np.pi*r)
def laws(sites,rho):
    k=len(sites); M=np.array([[K(a-b,rho) for b in sites] for a in sites]); I=np.eye(k)
    w=np.array(list(itertools.product((0,1),repeat=k)),dtype=float)
    A=w[:,:,None]*M[None]+(1-w)[:,:,None]*(I-M)[None]
    return np.clip(np.linalg.det(A),0,None)          # index: first site = highest bit
def exact_hop(r,rho):                                 # infinite chain, determinant formula for <b*_0 b_r>
    G=np.array([[K(i-j-1,rho)-(.5 if i==j+1 else 0) for j in range(r)] for i in range(r)])
    return abs(2.**(r-1)*np.linalg.det(G))
print('PART 1  infinite chain, V = 0: overlap of the window law with the law after exchange of 0 and r')
bad=0
for rho in (.5,.25):
    for r in (1,2,3):
        row=[]
        for a in (0,1,2,3,4,5):
            s=list(range(-a,r+a+1)); k=len(s)
            if k>13: break
            P=laws(s,rho); idx=np.arange(2**k); bx=k-1-s.index(0); by=k-1-s.index(r)
            sel=((idx>>bx)&1==1)&((idx>>by)&1==0); row.append(np.sum(np.sqrt(P[sel]*P[idx[sel]^(1<<bx)^(1<<by)])))
        ex=exact_hop(r,rho); bad+=any(v<ex-1e-9 for v in row)+any(row[i+1]>row[i]+1e-9 for i in range(len(row)-1))
        print(' density %.2f r=%d  windows:'%(rho,r),' '.join('%.5f'%v for v in row),' exact <b*_0 b_r> = %.5f'%ex)
print(' one covered site: (sum of roots)^2 and error of the best guess, windows of 2a sites around it')
for rho in (.5,.25):
    o=[]
    for a in (0,1,2,3,4,5,6):
        s=list(range(-a,a+1)); k=len(s); P=laws(s,rho); idx=np.arange(2**k); b=k-1-a; sel=(idx>>b)&1==1
        p1,p0=P[sel],P[idx[sel]^(1<<b)]; o.append('%.4f/%.4f'%(np.sum(np.sqrt(p1*p0))**2,np.sum(np.minimum(p1,p0)))); guard()
    print(' density %.2f'%rho,' '.join(o))
# linear guess from 2a neighbours, and its limit 1/mean(1/S) = 0 because S(k) = |k|/2pi near 0
o=[]
for a in (1,4,16,64,256):
    c=np.array([(K(0,.5)-K(0,.5)**2) if r==0 else -K(r,.5)**2 for r in range(2*a+1)])
    C=c[np.abs(np.subtract.outer(np.arange(2*a+1),np.arange(2*a+1)))]; o.append('%d: %.4f'%(a,1/np.linalg.inv(C)[a,a]))
print(' density 0.50, mean square error of the best LINEAR guess from a sites on each side:',', '.join(o))
# ---------------------------------------------------------------- part 2
def pairs(M,N,t1,V1,lam):
    j=np.arange(max(0,N-M),N//2+1); m0,ms,m2=M-N+j,N-2*j,j
    diag=-t1*ms+V1*m2-lam/M*(2*((m0+1)*ms+(ms+1)*m2)-2*(ms+m2))
    off=-lam/M*2*np.sqrt((m0[:-1]+1.)*ms[:-1]*(ms[:-1]-1.)*(m2[:-1]+1.))
    H=np.diag(diag.astype(float))+np.diag(off,1)+np.diag(off,-1); e,v=np.linalg.eigh(H); c=np.abs(v[:,0])
    bb=2*((m0+1)*ms+(ms+1)*m2)-2*(ms+m2); od=np.sum(c**2*bb)+2*np.sum(c[:-1]*c[1:]*2*np.sqrt((m0[:-1]+1.)*ms[:-1]*(ms[:-1]-1.)*(m2[:-1]+1.)))
    od/=4.*M*(M-1)                                     # <b*_x b_y>, x and y in different pairs
    def fall(m,k):
        r=np.ones(len(m))
        for i in range(k): r=r*(m-i)
        return r
    def prob(k0,ks,k2): return np.sum(c**2*fall(m0,k0)*fall(ms,ks)*fall(m2,k2))/fall(np.array([M]),k0+ks+k2)[0]
    from math import factorial as F
    out=[]
    for k in (0,2,4):                                   # partner and k other pairs are seen
        m=0.
        for k0 in range(k+1):
            for ks in range(k+1-k0):
                k2=k-k0-ks; mult=F(k)/(F(k0)*F(ks)*F(k2))
                m+=mult*(np.sqrt(prob(k0,ks+1,k2)/2*prob(k0+1,ks,k2))+np.sqrt(prob(k0,ks,k2+1)*prob(k0,ks+1,k2)/2))
        out.append(m**2)
    p0,ps,p2=prob(1,0,0),prob(0,1,0),prob(0,0,1)
    return od,out,(ps/2/(ps/2+p0) if p0+ps>0 else 0),(p2/(p2+ps/2))
print('PART 2  pairs of sites, one particle per pair on average, hop t1 = 1 inside a pair, hops lam/M between all pairs')
print(' lam    M   <b*_x b_y>   squares of the sums of roots (partner + 0, 2, 4 pairs seen)   q(partner empty) q(partner full)  limit')
for lam in (.2,.3,.5,1.):
    for M in (50,400,1200):
        od,o,q0,q1=pairs(M,M,1.,0.,lam); lim=max(0,(1-(1/(4*lam))**2)/4); print(' %.1f %5d  %.5f   %s   %.4f %.4f  %.5f'%(lam,M,od,' '.join('%.5f'%v for v in o),q0,q1,lim))
od,o,q0,q1=pairs(1200,720,1.,1.5,.7); print(' density .3, V1 = 1.5, lam = .7, M = 1200: %.5f  %s  q = %.4f %.4f'%(od,' '.join('%.5f'%v for v in o),q0,q1)); guard()
# ---------------------------------------------------------------- part 3
def torus(Lx,Ly,N,V):
    n=Lx*Ly; st=np.array([s for s in range(1<<n) if bin(s).count('1')==N],dtype=np.int64) if n<=16 else None
    S=lambda x,y:(x%Lx)+Lx*(y%Ly)
    if st is None:
        al=np.arange(1<<n,dtype=np.int32); c=np.zeros(1<<n,dtype=np.int8)
        for i in range(n): c+=((al>>i)&1).astype(np.int8)
        st=al[c==N].astype(np.int64); del al,c
    bonds=[(S(x,y),S(x+1,y)) for x in range(Lx) for y in range(Ly)]+[(S(x,y),S(x,y+1)) for x in range(Lx) for y in range(Ly)]
    D=sum(V*((st>>a)&1)*((st>>b)&1) for a,b in bonds)*1.
    def swap(a,b):
        s=np.flatnonzero((((st>>a)^(st>>b))&1)==1); return s,np.searchsorted(st,st[s]^((1<<a)|(1<<b)))
    T=[tuple(z.astype(np.int32) for z in swap(a,b)) for a,b in bonds]
    def app(v):
        w=D*v
        for s,u in T: w[s]-=v[u]
        return w
    v=np.ones(len(st)); v/=np.linalg.norm(v)
    for rep in range(3):                                # Lanczos with 25 steps, restarted
        Q=[v]; al,be=[],[]
        for i in range(25):
            w=app(Q[-1]); al.append(w@Q[-1])
            for q in Q: w-=(q@w)*q
            be.append(np.linalg.norm(w))
            if be[-1]<1e-10: break
            Q.append(w/be[-1])
        m=len(al); e,y=np.linalg.eigh(np.diag(al)+np.diag(be[:m-1],1)+np.diag(be[:m-1],-1)); v=np.abs(sum(y[i,0]*Q[i] for i in range(m))); v/=np.linalg.norm(v)
    del Q; f=v; res=np.linalg.norm(app(f)-e[0]*f); r=S(Lx//2,Ly//2); nb=lambda c:[S(c%Lx+1,c//Lx),S(c%Lx-1,c//Lx),S(c%Lx,c//Lx+1),S(c%Lx,c//Lx-1)]
    s,u=swap(0,r); G=.5*np.sum(f[s]*f[u]); s=s[(st[s]&1)==1]; u=np.searchsorted(st,st[s]^(1|(1<<r))); A,B=f[s]**2,f[u]**2; p=(A+B).sum(); o=[]
    R1=nb(0); R2=sorted(set(nb(0)+nb(r))); R3=[i for i in range(n) if i not in (0,r)]
    for W in ([],R1,R2,R3):
        key=np.zeros(len(s),dtype=np.int64)
        for i,x in enumerate(W): key+=((st[s]>>x)&1)<<i
        a,b=np.bincount(key,A,1<<len(W)),np.bincount(key,B,1<<len(W)); er=np.minimum(a,b).sum(); o.append('%d: %.4f %.4f'%(len(W),np.sqrt(er*(p-er)),np.sqrt(a*b).sum()))
    guard(); print(' %dx%d, %d particles, V=%g (residual %.0e): exact <b*_0 b_r> = %.4f; sites seen: guess bound, overlap | %s'%(Lx,Ly,N,V,res,G,' | '.join(o)))
print('PART 3  square lattice, t = 1, pair of farthest sites 0 and r. The guess bound is (e(p-e))^(1/2) for the best rule; the overlap with all other sites seen is the exact value')
torus(4,4,8,0.); torus(4,4,8,2.); torus(4,4,8,8.); torus(4,4,8,-2.); torus(4,5,10,0.); torus(4,5,5,2.)
# ---------------------------------------------------------------- part 4
rng=np.random.default_rng(5); n=6; idx=np.arange(64); viol=ctrl=tot=0; worst=9.
for trial in range(40):
    k=rng.integers(1,5); A=(rng.normal(size=(64,k))+1j*rng.normal(size=(64,k)))*np.exp(rng.normal(size=(64,1))*rng.choice([0,1,2])); R=A@A.conj().T; R/=np.trace(R).real; P=np.diag(R).real
    for x in range(n):
        for y in range(n):
            if x==y: continue
            s=idx[((idx>>x)&1==1)&((idx>>y)&1==0)]; u=s^(1<<x)^(1<<y); c=abs(R[s,u].sum()); B=np.sqrt(P[s]*P[u]).sum(); p=(P[s]+P[u]).sum()
            for rule in range(3):
                g=rng.integers(0,2,len(s)) if rule else (P[s]>P[u]).astype(int)
                e=np.where(g==1,P[u],P[s]).sum(); tot+=1; viol+=(c>B+1e-12)or(B>np.sqrt(e*(p-e))+1e-12); worst=min(worst,np.sqrt(e*(p-e))-B)
            ctrl+=c>1e-12                              # a rule that sees x and y has e = 0: the bound 0 must fail
print('PART 4  random mixed states, 6 sites: %d tests, violations %d, smallest margin %.1e; control with e = 0: violated in %d of %d'%(tot,viol,worst,ctrl,tot//3))
print('window monotonicity or lower bound violated in part 1: %d'%bad); print('peak %.0f MB'%peak())
