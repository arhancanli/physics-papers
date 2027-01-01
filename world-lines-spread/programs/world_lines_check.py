# Exact small check for world lines of hard-core lattice bosons in the ground state.
# H = -sum_b K_b + 2D sum_b n_x n_y on the torus (Z/L)^d, N particles; marked states (X, x in X).
# Prints for each case: max_X sum_x u_t(X,x); P(D(t)=0); max_z P(D(t)=z)-P(D(t)=0); sum_z P; E D_1^2/(2t) without mod L.
import sys, itertools, resource, numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def bonds(L,d):
    S=list(itertools.product(range(L),repeat=d)); ix={s:i for i,s in enumerate(S)}
    return [(ix[s],ix[tuple((c+(k==a))%L for k,c in enumerate(s))],a) for s in S for a in range(d)]
def system(L,d,N,D):
    V=L**d; X=np.array([sum(1<<i for i in c) for c in itertools.combinations(range(V),N)],dtype=np.int64); X.sort()
    n=len(X); occ=lambda Y,x:(Y>>x)&1
    def rank(Y,x):
        m=Y&((np.int64(1)<<x)-1); r=np.zeros(len(Y),dtype=np.int64)
        for i in range(V): r+=(m>>i)&1
        return r
    site=np.zeros((n,N),dtype=np.int64)
    for x in range(V):
        o=np.nonzero(occ(X,x))[0]; site[o,rank(X[o],x)]=x
    pot=np.zeros(n); R=[];C=[];MR=[];MC=[];MJ=[]
    for (x,y,a) in bonds(L,d):
        pot+=2*D*occ(X,x)*occ(X,y)
        for (p,q,sg) in ((x,y,1),(y,x,-1)):
            f=np.nonzero(occ(X,p)&(1-occ(X,q)))[0]; Y=X[f]^(1<<p)^(1<<q); g=np.searchsorted(X,Y)
            R.append(f);C.append(g)
            for j in range(N):
                s=site[f,j]; mv=s==p; s2=np.where(mv,q,s)
                mm=Y&((np.int64(1)<<s2)-1); r=np.zeros(len(Y),dtype=np.int64)
                for i in range(V): r+=(mm>>i)&1
                MR.append((f*N+j).astype(np.int32));MC.append((g*N+r).astype(np.int32));MJ.append(np.where(mv&(a==0),sg,0).astype(np.int8))
    R=np.concatenate(R);C=np.concatenate(C)
    H=sp.csr_matrix((-np.ones(len(R)),(R,C)),shape=(n,n))+sp.diags(pot)
    if n<400: w,v=np.linalg.eigh(H.toarray()); E,phi=w[0],v[:,0]
    else:
        w,v=eigsh(H,k=1,which='SA',tol=1e-13); E,phi=w[0],v[:,0]
    phi=phi*np.sign(phi.sum()); res=np.abs(H@phi-E*phi).max()
    MR=np.concatenate(MR);MC=np.concatenate(MC);MJ=np.concatenate(MJ)
    A=sp.csr_matrix((np.ones(len(MR)),(MR,MC)),shape=(n*N,n*N)); k=MJ!=0
    # entry (row = start, column = end): a hop of the mark in direction 1
    J=sp.csr_matrix((MJ[k].astype(float),(MR[k],MC[k])),shape=(n*N,n*N)); T=sp.csr_matrix((np.abs(MJ[k]).astype(float),(MR[k],MC[k])),shape=(n*N,n*N))
    return site,np.repeat(pot,N),A,J,T,E,phi,res
def run(L,d,N,D,times,dense=False):
    site,pot,A,J,T,E,phi,res=system(L,d,N,D); n=len(phi); V=L**d; P=np.repeat(phi,N); st=site.ravel(); m=P*P
    c=pot.max()+1; dg=c-pot; h=.25
    def apply(U):   # exp(h(c-H)) by its series, three coupled vectors for the moments of the displacement
        out=[u.copy() for u in U]; t=[u.copy() for u in U]
        for k in range(1,400):
            a,g0,g1,g2=t
            t=[(dg*a+A@a)*h/k,(dg*g0+A@g0)*h/k,(dg*g1+A@g1+J@g0)*h/k,(dg*g2+A@g2+2*(J@g1)+T@g0)*h/k]
            for o,x in zip(out,t): o+=x
            if max(np.abs(x).max() for x in t)<1e-18*max(1e-300,max(np.abs(o).max() for o in out)): break
        f=np.exp(h*(E-c)); return [o*f for o in out]
    U=[P*(st==0),P.copy(),np.zeros(n*N),np.zeros(n*N)]; t=0.; old=None; rows=[]
    print(f"d={d} L={L} N={N} D={D}: {n*N} marked states, E={E:.10f}, residual {res:.1e}, min Phi {phi.min():.2e}",flush=True)
    while t<max(times)-1e-9:
        U=apply(U); t+=h
        if min(abs(t-x) for x in times)<1e-9:
            u=U[0]/P; s=u.reshape(n,N).sum(1); law=np.bincount(st,weights=P*U[0],minlength=V)*V/N
            v=(P@U[2+1])/N
            ok=s.max()<=1+1e-10 and law.max()<=law[0]+1e-12 and abs(law.sum()-1)<1e-8 and v<=2*t*(1+1e-9) and u.min()>-1e-12 and np.abs(U[1]-P).max()<1e-8
            print(f"  t={t:6.2f} max sum u={s.max():.6f} P0={law[0]:.6f} max P-P0={law.max()-law[0]:+.1e} |sum-1|={abs(law.sum()-1):.0e} t^(d/2)P0={t**(d/2)*law[0]:.4f} L^d P0={V*law[0]:.4f} ED1^2/2t={v/(2*t):.5f} {'ok' if ok else 'FAILED'}",flush=True)
            rows.append((t,law.copy(),v,ok))
        if peak()>280: print("STOPPED: memory"); sys.exit(3)
    if dense:
        HH=np.diag(pot-E)-A.toarray(); w,Q=np.linalg.eigh(HH); x=Q@(np.exp(-w*t)*(Q.T@(P*(st==0)))); law2=np.bincount(st,weights=P*x,minlength=V)*V/N
        print(f"  full matrix against series: largest difference {np.abs(law2-rows[-1][1]).max():.1e}; lowest level of H_m - E = {w[0]:.1e}"); assert np.abs(law2-rows[-1][1]).max()<1e-9 and w[0]>-1e-9
    return rows
def box_gap(D):   # lowest energy of sum_b (n_x+n_y-K_b+2D n_x n_y) in the open cube of 8 sites, by number
    S=list(itertools.product((0,1),repeat=3)); B=[(i,j) for i in range(8) for j in range(i) if sum(abs(a-b) for a,b in zip(S[i],S[j]))==1]; out=[]
    for n in range(9):
        c=[sum(1<<i for i in t) for t in itertools.combinations(range(8),n)]; ix={x:i for i,x in enumerate(c)}; M=np.zeros((len(c),)*2)
        for x in c:
            for i,j in B:
                a,b=(x>>i)&1,(x>>j)&1; M[ix[x],ix[x]]+=a+b+2*D*a*b
                if a!=b: M[ix[x],ix[x^(1<<i)^(1<<j)]]-=1
        out.append(np.linalg.eigvalsh(M)[0])
    return out
def lemma_a(D):   # identity behind |f(n+1)-f(n)| <= 6+12|D| in the open box 2x2x3, both directions, n = 1..10
    S=list(itertools.product((0,1),(0,1),(0,1,2))); V=len(S); B=[(i,j) for i in range(V) for j in range(i) if sum(abs(a-b) for a,b in zip(S[i],S[j]))==1]; nb=[[j for j in range(V) if (i,j) in B or (j,i) in B] for i in range(V)]
    def sector(n):
        c=[sum(1<<i for i in t) for t in itertools.combinations(range(V),n)]; ix={x:i for i,x in enumerate(c)}; M=np.zeros((len(c),)*2)
        for x in c:
            for i,j in B:
                a,b=(x>>i)&1,(x>>j)&1; M[ix[x],ix[x]]+=2*D*a*b
                if a!=b: M[ix[x],ix[x^(1<<i)^(1<<j)]]-=1
        w,v=np.linalg.eigh(M); return c,ix,M,w[0],np.abs(v[:,0])
    sec=[sector(n) for n in range(V+1)]; worst=0.; f=[s[3] for s in sec]
    for n in range(V):
        for up in (1,0):
            c,ix,M,E,phi=sec[n+1] if up else sec[n]; c0,ix0,M0,E0,phi0=sec[n] if up else sec[n+1]; Psi=np.zeros(len(c)); extra=np.zeros(len(c))
            for k,Y in enumerate(c):
                for y in range(V):
                    if ((Y>>y)&1)==up:
                        a=sum((Y>>q)&1 for q in nb[y]); e=len(nb[y])-a; p=phi0[ix0[Y^(1<<y)]]; Psi[k]+=p; extra[k]+=p*((1+2*D)*a-e if up else e-(1+2*D)*a)
            worst=max(worst,np.abs(M@Psi-E0*Psi-extra).max())
    assert max(abs(f[n+1]-f[n]) for n in range(V))<=6+12*abs(D); return worst
def rectangle(edges,holes):   # contents: different particles 1, 2, ..., and 0 = hole; number of arrangements reached by hops
    start=tuple(list(range(1,7-holes))+[0]*holes); seen={start}; todo=[start]
    while todo:
        c=todo.pop()
        for a,b in edges:
            if (c[a]==0)!=(c[b]==0):
                e=list(c); e[a],e[b]=e[b],e[a]; e=tuple(e)
                if e not in seen: seen.add(e); todo.append(e)
    return len(seen)
if __name__=="__main__":
    R6=[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]; ring6=[(0,1),(1,2),(2,5),(5,4),(4,3),(3,0)]
    a,b=rectangle(R6,2),rectangle(ring6,2); print(f"2x3 rectangle, two holes: {a} of 360 arrangements reached; control, ring of six: {b} of 360"); assert a==360 and b<360
    for D in (-.5,0.,1.,3.,-1.):
        g=box_gap(D); print(f"D={D}: box energies for n=0..8:"," ".join(f"{x:.3f}" for x in g)); assert abs(g[0])+abs(g[1])<1e-12 and (min(g[2:])>1e-3 if D>-1 else max(g)<1e-12)
    for D in (-.5,0.,3.): w=lemma_a(D); print(f"D={D}: identity for one particle more or less, largest error {w:.1e}"); assert w<1e-10
    ALL=[]; run_=run; run=lambda *a,**k: ALL.extend(run_(*a,**k))
    run(3,2,3,1.,(1,4),dense=True)
    run(3,3,3,-.5,(1,8)); run(4,2,8,-.5,(1,8))
    for D in (0.,1.,3.): run(3,3,3,D,(.5,1,2,4,8))
    for D in (0.,3.): run(4,2,4,D,(.5,1,2,4,8))
    for D in (0.,3.): run(4,2,8,D,(.5,1,2,4,8))
    print("CONTROL: rings, no exchange possible")
    for L in (8,12,16): run(L,1,L//2,0.,(1,4,16,L*L/4))
    bad=sum(not r[3] for r in ALL); print(f"{len(ALL)} rows, {bad} failed; peak {peak():.0f} MB; end"); sys.exit(bad>0)
