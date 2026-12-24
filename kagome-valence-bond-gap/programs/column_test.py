# Test of the lemma on one closed column. Region = faces (0,0),(1,0); column K = all vertices with x = 1. The matrix with K closed must be a product (cross ratios); comparison constant C; angle bound c^2 <= 1 - C^-2 for random
# graded subspaces on the two sides. Control: closing only half of the column must break the product. Floating point.
import os,sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from regions import *
random.seed(5); rng=np.random.default_rng(5)
def split(G):
    left=[i for i in G.leg if (lambda v:v[0]<1 or (v[0]==1 and min(w[1] for w in G.E[i])<=-1 and v==(1,0-0,0) ))(G.E[i][0] if G.E[i][0] in G.R else G.E[i][1])]
    return left
for m in (5,3):
    G=Gram([(0,0),(1,0)],m,False,np.float64); K=[v for v in G.R if v[0]==1]; ends=[i for i in G.leg if (G.E[i][0] in K) or (G.E[i][1] in K)]
    left=split(G); right=[i for i in G.leg if i not in left]; ls=sorted(set(G.lab)); ix={l:n for n,l in enumerate(ls)}
    part=lambda l,I:(tuple(t for t in l[0] if t[0] in I),tuple(t for t in l[1] if t[0] in I)); La=[(part(l,left),part(l,right)) for l in ls]; pos={p:n for n,p in enumerate(La)}
    if m==5: print("column K",K,"legs at K",len(ends),"left legs",len(left),"right legs",len(right))
    for tau in (.5,.9):
        Z=G.Z(tau,None); out=[]
        for name,verts in (("whole column",K),("control: half of the column",K[:2])):
            ZK=G.Z(tau,None,G.mask(set(verts))); lefts=sorted({p[0] for p in La}); worst=0;tests=0
            nz=np.argwhere(abs(ZK)>1e-12)
            for _ in range(60000):
                i,j=nz[random.randrange(len(nz))]; k,l=nz[random.randrange(len(nz))]; a,b=La[i];a2,b2=La[j];c,d=La[k];c2,d2=La[l]
                q=[pos.get(t) for t in ((a,d),(a2,d2),(c,b),(c2,b2))]
                if None in q: continue
                tests+=1; worst=max(worst,abs(ZK[i,j]*ZK[k,l]-ZK[q[0],q[1]]*ZK[q[2],q[3]])/abs(ZK[i,j]*ZK[k,l]))
            w=sl.eigh(ZK,Z,eigvals_only=True); C=(w[-1]/w[0])**.5; out.append((name,tests,worst,w[0],w[-1],C))
        for o in out: print("2Sz %d tau %.1f %s: %d cross ratios, largest relative defect %.1e; rho^(K)/rho in [%.4f, %.4f], C = %.4f"%(m,tau,*o))
        assert out[0][2]<1e-10 and out[1][2]>1e-6
        # angle inequality: U = vectors sum over left labels in a random graded subspace (blocks: parity and Sz of the left part), V alike on the right
        C=out[0][5]; best=0
        def sub(side,keep):
            g={}
            for n,p in enumerate(La):
                q=p[side]; key=(sum(t[1]==0 for t in q[0])*0+len(q[1])%2,len(q[1])-2*sum(t[1] for t in q[1])); g.setdefault(key,{}).setdefault(q,None)
            B={}
            for key,qs in g.items(): qs=sorted(qs); r=max(1,int(round(keep*len(qs)))); B[key]=(qs,np.linalg.qr(rng.normal(size=(len(qs),r)))[0])
            cols=[]
            for key,(qs,Q) in B.items():
                others=sorted({p[1-side] for p in La if p[side] in set(qs)})
                for o in others:
                    M=np.zeros((len(La),Q.shape[1])); 
                    for t,q in enumerate(qs):
                        n=pos.get((q,o) if side==0 else (o,q)); 
                        if n is not None: M[n]=Q[t]
                    cols.append(M)
            M=np.concatenate(cols,1); u,s,_=np.linalg.svd(M,full_matrices=False); return u[:,s>1e-9]
        for rep in range(6):
            U,V=sub(0,rng.uniform(.2,.6)),sub(1,rng.uniform(.2,.6)); h=np.linalg.cholesky(Z).T; qu=np.linalg.qr(h@U)[0];qv=np.linalg.qr(h@V)[0]; s=np.linalg.svd(qu.T@qv,compute_uv=False); hk=np.linalg.cholesky(G.Z(tau,None,G.mask(set(K)))).T; sk=np.linalg.svd(np.linalg.qr(hk@U)[0].T@np.linalg.qr(hk@V)[0],compute_uv=False)
            assert np.all((sk<1e-6)|(sk>1-1e-9)),"projections do not commute in the column metric"; best=max(best,max([t for t in s if t<1-1e-9],default=0))
        print("   angles: largest cos %.4f <= bound (1-C^-2)^(1/2) = %.4f; in the metric rho^(K) all cosines are 0 or 1"%(best,(1-C**-2)**.5)); assert best<=(1-C**-2)**.5+1e-9
print("RESULT column_test OK maxrss %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
