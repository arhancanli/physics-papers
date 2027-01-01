# second program set, written separately: cylinders of kagome (c up triangles round, h horizontal chains) by a transfer matrix in the two-layer label space.
import itertools, sys, numpy as np, scipy.linalg as sl, resource
r=67/64; q=2**-.5
def eps(a,b): return q*((a==1 and b==2)-(a==2 and b==1))
def up(l,rr,a): return float(l==rr==a==0)+(a==0)*eps(l,rr)+(l==0)*eps(rr,a)+(rr==0)*eps(a,l)
def dn(l,rr,a): return float(l==rr==a==0)+(rr==0)*eps(l,a)+(l==0)*eps(a,rr)+(a==0)*eps(rr,l)     # anticlockwise: left, apex below, right
UP=np.array([[[up(l,s,a) for a in range(3)] for s in range(3)] for l in range(3)]); DN=np.array([[[dn(l,s,a) for a in range(3)] for s in range(3)] for l in range(3)])
g=np.zeros((2,3,3)); g[0,0,1]=g[0,1,0]=g[1,0,2]=g[1,2,0]=1
def kron(vs):
    o=np.ones(1)
    for v in vs: o=np.kron(o,v)
    return o
def layer(c,cut=False,ops=None):
    """returns list of (weight-root, sign, A[d,u]) rows; site 0 cut: own labels (a in U_0, b in D_{c-1})"""
    n=2*c; A=[];S=[];K=[]
    site0=[(a,b,(r if a else 1)**.5*(r if b else 1)**.5) for a in range(3) for b in range(3)] if cut else None
    for spins in itertools.product((1,2),repeat=n-1 if cut else n):
        first=[None] if not cut else site0
        for f in first:
            if cut: opts=[[(f[0],f[1])]]+[[(s,0),(0,s)] for s in spins]; w=f[2]
            else: opts=[[(s,0),(0,s)] for s in spins]; w=1.
            # sum over uses, kept apart by the use of site 0
            tot={}
            for ch in itertools.product(*opts):
                a=[x[0] for x in ch]; b=[x[1] for x in ch]
                Us=[UP[a[2*i],a[2*i+1]] for i in range(c)]; Ds=[DN[b[2*i+1],b[(2*i+2)%n]] for i in range(c)]
                if any(not v.any() for v in Us) or any(not v.any() for v in Ds): continue
                k=int(b[0]!=0); tot[k]=tot.get(k,0)+w*np.outer(kron(Ds),kron(Us))
            for k in (0,1): pass
            z=np.zeros((3**c,3**c)); A.append((tot.get(0,z),tot.get(1,z))); K.append((f,spins))
    return np.array([x[0] for x in A]),np.array([x[1] for x in A]),K
def two(X,Y):   # X,Y [p,d,u] -> [d d', u u']
    D=X.shape[1]; return np.einsum('pau,pbv->abuv',X,Y,optimize=True).reshape(D*D,D*D)
def glue(c):
    G=np.einsum('sod,sOD->oOdD',g,g)     # own label below o, label of next layer d
    T=G
    for _ in range(c-1):
        T=np.einsum('oOdD,abcd->oaObdcDd',T,G) if False else np.einsum('oOdD,abef->oaObdeDf',T,G); s=T.shape; T=T.reshape(s[0]*s[1],s[2]*s[3],s[4]*s[5],s[6]*s[7])
    D=3**c; return T.reshape(D*D,D*D)
def run(c,H):
    D=3**c; A0,A1,_=layer(c); C0,C1,_=layer(c,cut=True); G=glue(c)
    nz=np.array([sum(x!=0 for x in t)%2 for t in itertools.product(range(3),repeat=c)])
    sz=np.array([sum((x==1)-(x==2) for x in t) for t in itertools.product(range(3),repeat=c)])
    sg=(1,-1); E={}
    for t in (0,1):
        for u in (0,1): E[t,u]=two(A0+sg[t]*A1,A0+sg[u]*A1)
    Ecut={s:two(C0,C0)+s*two(C1,C1) for s in (1,-1)}      # b of site 0 is diagonal: own label the same in both layers
    p_bot=np.repeat(nz,D); 
    def form(Ms):  # product of layers -> matrix on (d,u outer labels)
        X=Ms[0]
        for M in Ms[1:]: X=X@G@M
        X=(G.T@X@G).reshape(D,D,D,D).transpose(0,2,1,3).reshape(D*D,D*D); return (X+X.T)/2 if np.allclose(X,X.T,atol=1e-9*abs(X).max()) else X
    nb=np.repeat(nz,D); nt=np.tile(nz,D)
    print(f"c={c}: labels {D*D}")
    for h in range(1,H+1):
        F={k:form([E[k]]*h) for k in E}; F={k:v/np.trace(F[0,0]) for k,v in F.items()}
        right=[t for t in (0,1) if np.trace(F[0,0][np.ix_((nb+nt)%2==t,(nb+nt)%2==t)])>1e-9]; assert len(right)==1; R=(nb+nt)%2==right[0]
        ov={}
        def half(M): w,U=np.linalg.eigh((M+M.T)/2); k=w>1e-11*w[-1]; return U[:,k]/np.sqrt(w[k]), w[0]/w[-1]
        idx=[np.nonzero(R&(nb==p))[0] for p in (0,1)]; W={}
        cond=1
        for p in (0,1):
            for t in (0,1): W[p,t],k=half(F[t,t][np.ix_(idx[p],idx[p])]); cond=min(cond,k)
        m=lambda a,b,M: np.linalg.norm(W[a].T@M@W[b],2)
        flux=max(m((p,0),(p,1),F[0,1][np.ix_(idx[p],idx[p])]) for p in (0,1)); par=max(m((0,t),(1,t),F[t,t][np.ix_(idx[0],idx[1])]) for t in (0,1)); both=max(m((0,0),(1,1),F[0,1][np.ix_(idx[0],idx[1])]),m((0,1),(1,0),F[1,0][np.ix_(idx[0],idx[1])]))
        Fp=form([Ecut[1]]*h); Fm=form([Ecut[-1]]*h); I=np.nonzero(R)[0]; Fp=Fp[np.ix_(I,I)];Fm=Fm[np.ix_(I,I)]
        w,U=np.linalg.eigh(Fp); ok=w[0]>1e-11*w[-1]; U=U/np.sqrt(np.maximum(w,1e-300)); mu=np.linalg.norm(U.T@Fm@U,2) if ok else 1.
        # change of the ratio of cutting l:  Z(l)/Z(0) over all x in V^0 (Lemma 3 (1))
        Q=W0=np.linalg.eigh(F[0,0][np.ix_(I,I)]); kk=Q[0]>1e-11*Q[0][-1]; X=Q[1][:,kk]/np.sqrt(Q[0][kk]); z=np.linalg.eigvalsh(X.T@Fp@X)
        print(f" h={h}: overlap other flux {flux:.4g}, other parity {par:.4g}, both {both:.4g} | cut l: max |mu|={mu:.4f}, C of |y|_0^2<=C|y|_1^2 = {(1+mu)/(1-mu) if mu<1-1e-9 else float('inf'):.3f} | Z(l)/Z(0) max/min {z[-1]/z[0]:.4g} | null vectors of the form (0,1): {sum(len(idx[p])-W[p,1].shape[1] for p in (0,1))}, (0,0): {sum(len(idx[p])-W[p,0].shape[1] for p in (0,1))}",flush=True)
    # LTQO: middle chain observable = singlet projection on sites 1,2 (bond of a down triangle) and 0,1 (up triangle)
    n=2*c
    def op(i,j):
        sp=list(itertools.product((1,2),repeat=n)); ix={s:k for k,s in enumerate(sp)}; O=np.zeros((len(sp),)*2)
        for s in sp:
            if s[i]!=s[j]:
                t=list(s); t[i],t[j]=s[j],s[i]; O[ix[s],ix[s]]+=.5; O[ix[tuple(t)],ix[s]]-=.5
        return O
    for (i,j) in ((1,2),(0,1),(1,3)):
        O=op(i,j)
        for t in (0,1):
            AA=A0+sg[t]*A1; EO=two(AA,np.einsum('pq,qdu->pdu',O,AA)); L=[]
            for k in range(0,(H-1)//2+1):
                N=form([E[t,t]]*k+[EO]+[E[t,t]]*k); Z=form([E[t,t]]*(2*k+1)); s=np.trace(Z); res=[]
                for p in (0,1):
                    I=np.nonzero(((nb+nt)%2==right[0])&(nb==p))[0]; a=N[np.ix_(I,I)]/s; b=Z[np.ix_(I,I)]/s; w,U=np.linalg.eigh((b+b.T)/2); kk=w>1e-11*w[-1]; U=U[:,kk]/np.sqrt(w[kk]); e=np.linalg.eigvalsh(U.T@(a+a.T)@U/2); res.append((e[0],e[-1]))
                L.append(res)
            for p in (0,1): print(f" singlet({i},{j}) sector p={p} flux={t}: spread n=0.. "+" ".join(f"{x[p][1]-x[p][0]:.3g}" for x in L)+f" | last interval {L[-1][p][0]:.7f} {L[-1][p][1]:.7f}",flush=True)
    # comparison constant, one end: lower part = one chain with its lower labels traced, n chains between; O = rank one on own labels
    for t in (0,1):
        out=[]
        for n1 in range(1,6):
            X=E[t,t].copy()
            for _ in range(n1-1): X=X@G@E[t,t]
            X=(X@G).reshape(D,D,D,D)           # [m,m' (labels of the annulus at its lower rim); x,x' outer labels]
            low=(E[t,t].reshape(D,D,D,D).trace(axis1=0,axis2=1).reshape(D*D)@G).reshape(D,D)   # state of the lower part on labels m
            best=1.
            for p in (0,1):
                Im=np.nonzero(nz==p)[0]; 
                for pt in (0,1):
                    Ix=np.nonzero(nz==pt)[0]; Y=X[np.ix_(Im,Im,Ix,Ix)]; Z=np.einsum('abxy,ab->xy',Y,low[np.ix_(Im,Im)])
                    if abs(np.trace(Z))<1e-12: continue
                    w,U=np.linalg.eigh(Z); 
                    if w[0]<1e-12*w[-1]: best=float('inf'); continue
                    U=U/np.sqrt(w); Y=np.einsum('abxy,xi,yj->abij',Y,U,U,optimize=True); rng=np.random.default_rng(1)
                    for tr in range(6):
                        v=rng.normal(size=len(Im)); 
                        for it in range(60):
                            M=np.einsum('a,b,abij->ij',v,v,Y,optimize=True); e,V=np.linalg.eigh((M+M.T)/2)
                            if e[0]<1e-13*e[-1]: best=float('inf'); break
                            hi=np.einsum('abij,i,j->ab',Y,V[:,-1],V[:,-1]); lo=np.einsum('abij,i,j->ab',Y,V[:,0],V[:,0]); 
                            k=e[-1]/e[0]; best=max(best,k)
                            try: ee,vv=sl.eigh((hi+hi.T)/2,(lo+lo.T)/2+1e-14*np.eye(len(Im))*np.trace(lo)); v2=vv[:,-1]/np.linalg.norm(vv[:,-1])
                            except Exception: break
                            if abs(abs(v2@v)-1)<1e-10: break
                            v=v2
            out.append(best)
        print(f" comparison constant (one end, flux {t}), n=1..5: "+" ".join(f"{b:.4g}" for b in out),flush=True)
for c,H in ((2,9),(3,9)): run(c,H)
print("RESULT cyl done, MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
