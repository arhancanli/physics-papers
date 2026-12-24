# Second program for the pair angles c1 (nearest faces) and c2 (faces joined by an edge), written separately: literal spin vectors, largest cosine below 1 by a Lanczos iteration. Floating point.
# usage: small_overlap_numeric.py near|leg "1/16,1/2"
import numpy as np, itertools, sys, resource, time
MB=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
SQ=1/np.sqrt(2)
def nb(v):                                       # neighbours of a vertex of the honeycomb lattice, in cyclic order (types 0,1,2)
    s,i,j=v
    return [('B',i,j),('B',i-1,j),('B',i,j-1)] if s=='A' else [('A',i,j),('A',i+1,j),('A',i,j+1)]
def hexa(i,j): return [('A',i,j),('B',i,j),('A',i+1,j),('B',i+1,j-1),('A',i+1,j-1),('B',i,j-1)]
edge=lambda v,w: (v,w) if v[0]=='A' else (w,v)
def inc(v): return [edge(v,w) for w in nb(v)]
def edges(R): return sorted({e for v in R for e in inc(v)})
def items(R,lab=()):
    """all coverings of the vertex set R with all free spins: (outer labels, labels on lab, arrows on the rest, spin vector on the rest)"""
    R=set(R); E=edges(R); lab=list(lab); rest=[e for e in E if e not in lab]; legs=[e for e in rest if not (e[0] in R and e[1] in R)]
    out=[]
    for bits in itertools.product((0,1),repeat=len(E)):
        o={e:e[b] for e,b in zip(E,bits)}
        ins={v:[k for k,e in enumerate(inc(v)) if o[e]==v] for v in R}
        if any(len(x)%2 for x in ins.values()): continue
        pairs=[]
        for v,x in ins.items():
            if x: k=x[0] if (x[0]+1)%3==x[1] else x[1]; pairs.append((inc(v)[k],inc(v)[(k+1)%3]))
        free=[e for e in E if o[e] not in R]; pos={e:k for k,e in enumerate(rest)}
        for labs in itertools.product((0,1),repeat=sum(1 for e in lab if o[e] in R)):
            it=iter(labs); ls={e:next(it) for e in lab if o[e] in R}
            for fs in itertools.product((0,1),repeat=len(free)):
                fsd=dict(zip(free,fs))
                if any(e in lab for e in free):  # a labelled edge that points away carries no spin here
                    if any(fsd[e] for e in free if e in lab): continue
                vec={0:1.0}; ok=True
                def put(vec,assign):             # assign: list of (amplitude, {edge:spin})
                    new={}
                    for idx,a in vec.items():
                        for am,d in assign:
                            i2=idx; good=True
                            for e,s in d.items():
                                if e in ls: good&=(ls[e]==s)
                                else: i2|=s<<pos[e]
                            if good: new[i2]=new.get(i2,0)+a*am
                    return new
                for a,b in pairs: vec=put(vec,[(SQ,{a:0,b:1}),(-SQ,{a:1,b:0})])
                for e in free:
                    if e not in lab: vec=put(vec,[(1.0,{e:fsd[e]})])
                la=tuple(0 if o[e] in R else 1+fsd[e] for e in legs)
                lb=tuple(1+ls[e] if o[e] in R else 0 for e in lab)      # 0: points away from R; 1+s: points into R with spin s
                ar=tuple(int(o[e]==e[1]) for e in rest); v=np.zeros(1<<len(rest)); v[list(vec)]=list(vec.values()); out.append((la,lb,ar,v))
    return legs,lab,out
def idx3(t):
    k=0
    for x in t: k=3*k+x
    return k
def gram(R,lab,tau,order=None):
    legs,lab,it=items(R,lab); order=order or legs; perm=[legs.index(e) for e in order]
    I=np.array([idx3(tuple(la[p] for p in perm)+lb) for la,lb,_,_ in it]); A=np.array([x[2] for x in it]); M=np.array([x[3] for x in it])
    H=(A[:,None,:]!=A[None,:,:]).sum(2) if len(it)<1500 else np.array([(A!=a).sum(1) for a in A])
    G=(M@M.T)*np.power(float(tau),H); n=3**(len(legs)+len(lab)); U=np.unique(I); P=np.zeros((len(U),len(it))); P[np.searchsorted(U,I),np.arange(len(it))]=1
    out=np.zeros((n,n)); out[np.ix_(U,U)]=P@G@P.T; return out
def halfinv(r):
    w,v=np.linalg.eigh(r); k=w>1e-9*w.max(); return (v[:,k]/np.sqrt(w[k]))@v[:,k].T,int(k.sum())
def fac(g):
    w,v=np.linalg.eigh(g); k=w>1e-12*w.max(); return (v[:,k]*np.sqrt(w[k])).T
def dev(r,N): d=np.diag(r)>1e-12; return np.abs(np.linalg.eigvalsh(r[np.ix_(d,d)]/N-np.eye(d.sum()))).max()
def largest(K,n,filt,steps=45):
    """Lanczos with full reorthogonalisation for K^filt (1-K); Rayleigh quotient of K in the best vector (a lower estimate of the largest eigenvalue below 1)"""
    def f(x):
        for _ in range(filt): x=K(x)
        return x-K(x)
    x=np.random.default_rng(1).normal(size=n); x=f(x); nx=np.linalg.norm(x)
    if nx<1e-9*np.sqrt(n): return 0.0,nx/np.sqrt(n)              # K is a projection: commuting case
    V=[x/nx]; T=np.zeros((steps,steps))
    for j in range(steps):
        w=f(V[j]); 
        for _ in (0,1):
            for i,u in enumerate(V): c=u@w; T[i,j]+=c; w=w-c*u
        nw=np.linalg.norm(w)
        if j==steps-1 or nw<1e-14*nx: break
        T[j+1,j]=nw; V.append(w/nw)
    m=len(V); w,y=np.linalg.eigh((T[:m,:m]+T[:m,:m].T)/2); v=sum(c*u for c,u in zip(y[:,-1],V)); v=v-K(v); v/=np.linalg.norm(v); kv=K(v); k=v@kv; return np.sqrt(k),np.linalg.norm(kv-k*v)/k
f1=hexa(0,0)
def near(tau,filt):
    f2=hexa(1,0); B=[v for v in f1 if v in f2]; assert len(B)==2
    A=[v for v in f1 if v not in B]; C=[v for v in f2 if v not in B]; eB=edges(B)
    dA=[e for e in edges(A) if e in eB]; dC=[e for e in edges(C) if e in eB]; assert len(dA)==len(dC)==2
    gA=gram(A,dA,tau); gC=gram(C,dC,tau); oa=[e for e in edges(A) if e not in dA and not(e[0] in A and e[1] in A)]; oc=[e for e in edges(C) if e not in dC and not(e[0] in C and e[1] in C)]
    rB=gram(B,(),tau,dA+dC); rX=gram(f1,(),tau,oa+dC); rY=gram(f2,(),tau,oc+dA)
    t=np.einsum('axby,xpyq->apbq',gA.reshape(81,9,81,9),rB.reshape(9,9,9,9),optimize=True).reshape(729,729); chk=abs(t-rX).max()
    KA=fac(gA).reshape(-1,81,9); KC=fac(gC).reshape(-1,81,9); iX,nX=halfinv(rX); iY,nY=halfinv(rY); rA,rC=KA.shape[0],KC.shape[0]; RB=rB.reshape(9,9,9,9)
    e=(dev(rX,2),dev(rB,1),dev(np.einsum('axbx->ab',gA.reshape(81,9,81,9)),2))
    def Sx(x):                                   # x[c,bA,hA] -> u[a,bC,hC]
        x=(iY@x.reshape(729,-1)).reshape(81,9,rA); u=np.zeros((81,9,rC))
        for h in range(0,rA,48):
            y=np.einsum('hcp,cxk->hpxk',KC,x[:,:,h:h+48],optimize=True)            # hC,bC,bA,hA
            z=np.einsum('xpyq,hqyk->hpxk',RB,y,optimize=True); u+=np.einsum('kax,hpxk->aph',KA[h:h+48],z,optimize=True)
        return (iX@u.reshape(729,-1)).reshape(81,9,rC)
    def Sy(u):
        u=(iX@u.reshape(729,-1)).reshape(81,9,rC); x=np.zeros((81,9,rA))
        for h in range(0,rC,48):
            y=np.einsum('kax,aph->kxph',KA,u[:,:,h:h+48],optimize=True); z=np.einsum('xpyq,kyqh->kxph',RB,y,optimize=True); x+=np.einsum('hcp,kxph->cxk',KC[h:h+48],z,optimize=True)
        return (iY@x.reshape(729,-1)).reshape(81,9,rA)
    c=largest(lambda x: Sy(Sx(x)).ravel(),729*rA,filt); return c,e,chk,(nX,rA)
def leg(tau,filt):
    f2=hexa(2,-1); e0=[e for e in edges(f1) if e in edges(f2)]; assert len(e0)==1; e0=e0[0]
    gA=gram(f1,(e0,),tau); gC=gram(f2,(e0,),tau); KA=fac(gA).reshape(-1,243,3); KC=fac(gC).reshape(-1,243,3); rA,rC=len(KA),len(KC)
    # on e: basis eps = (arrow into f1, s) : 0,1 ; (arrow into f2, s) : 2,3 ; metric 1 + tau * exchange of the ends
    m=np.kron(np.array([[1,tau],[tau,1]]),np.eye(2)); w,v=np.linalg.eigh(m); mh=(v*np.sqrt(np.clip(w,0,None)))@v.T
    def T(K,own):                                # K[h,a,al] -> T[h,eps; a,lam], lam = 0 (in), 1+s (out,s)
        t=np.zeros((K.shape[0],4,243,3)); q=2*own
        for s in (0,1): t[:,q+s,:,0]=K[:,:,1+s]; t[:,2-q+s,:,1+s]=K[:,:,0]
        return np.einsum('ij,hjal->hial',mh,t,optimize=True).reshape(-1,729)
    TA=T(KA,0); TC=T(KC,1)
    def orth(t):
        i,n=halfinv(t.T@t); return t@i,n
    QA,nX=orth(TA); QC,nY=orth(TC); PA=(QA@QA.T).reshape(rA,4,rA,4); PC=(QC@QC.T).reshape(rC,4,rC,4)
    def K(x):                                    # x in range of Pi_Y: Pi_Y Pi_X Pi_Y
        x=x.reshape(rA,4,rC); y=(PC.reshape(4*rC,4*rC)@x.transpose(2,1,0).reshape(4*rC,rA)).reshape(rC,4,rA)
        z=(PA.reshape(4*rA,4*rA)@y.transpose(2,1,0).reshape(4*rA,rC)).reshape(rA,4,rC)
        return (PC.reshape(4*rC,4*rC)@z.transpose(2,1,0).reshape(4*rC,rA)).reshape(rC,4,rA).transpose(2,1,0).ravel()
    return largest(K,4*rA*rC,filt),(nX,rA)
if __name__=="__main__":
    # control of the overlap rule by literal chains: 5 chains of 3 spins around two triangles (15 spins), tau = 1/2
    B=[('A',0,0),('B',0,0)]; E=edges(B); legs,_,it=items(B,()); I=[idx3(x[0]) for x in it]; V=np.zeros((81,2**15))
    for (la,lb,ar,v),k in zip(it,I):
        w=np.zeros((2,)*15); T=v.reshape((2,)*5)                          # axis r of T is edge number 4-r
        for sp in itertools.product((0,1),repeat=5):
            a=T[tuple(sp)];
            if a==0: continue
            f=np.array([a])
            for q in range(5):                                            # q-th axis: edge 4-q; chain positions 1,2,3, position 1 = A end
                s=np.zeros(2); s[sp[q]]=1; S=np.array([[0,SQ],[-SQ,0]])   # singlet from odd to even position
                f=np.kron(f,(np.einsum('a,cb->abc',s,S) if ar[4-q]==0 else np.einsum('ab,c->abc',S,s)).ravel())
            w+=f.reshape(w.shape)
        V[k]+=w.ravel()
    print("literal chains of 3 spins against the arrow metric: deviation %.1e"%abs(V@V.T-gram(B,(),0.5)).max(),flush=True); del V
    mode=sys.argv[1]; 
    for a in sys.argv[2].split(","):
        tau=eval(a); t0=time.time(); filt=12 if tau>0.5 else 1
        if mode=="near": (c,r),e,chk,n=near(tau,filt); print("near tau %s c1 %.6f relative residual %.1e | norms: star %.6f B %.6f A %.6f | factorisation %.0e | rank star %d A %d | %.0f s %.0f MB"%(a,c,r,*e,chk,*n,time.time()-t0,MB()),flush=True)
        else: (c,r),n=leg(tau,filt); print("leg tau %s c2 %.6f relative residual %.1e | rank %d %d | %.0f s %.0f MB"%(a,c,r,*n,time.time()-t0,MB()),flush=True)
        if MB()>450: sys.exit("memory stop")
    print("RESULT",mode,"done")
