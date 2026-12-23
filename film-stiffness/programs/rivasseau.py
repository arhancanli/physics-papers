"""Classical rotors on random graphs with six vertices: G(0,y) <= sum_z G_K(0,z) G(z,y) (Lemma 2.2); control: one boundary vertex left out."""
import numpy as np, itertools, sys
rng=np.random.default_rng(11); N=10; n=6; ctl=len(sys.argv)>1 and sys.argv[1]=="control"
th=np.hstack([np.zeros((N**(n-1),1)),2*np.pi*np.array(list(itertools.product(range(N),repeat=n-1)))/N]); C=np.cos(th[:,:,None]-th[:,None,:])
def corr(K):
    w=np.exp(sum(v*(C[:,i,j]-1) for (i,j),v in K.items())); return np.einsum("s,sij->ij",w,C)/w.sum()
bad=0; big=0; used=0; y=n-1
for t in range(150):
    K={p:rng.choice([.2,.6,1.2])*rng.random() for p in itertools.combinations(range(n),2) if rng.random()<.6}
    B=[0]+[i for i in range(1,n-1) if rng.random()<.4]; KB={p:v for p,v in K.items() if p[0] in B or p[1] in B}
    Z=sorted({(set(p)-set(B)).pop() for p in KB if len(set(p)-set(B))==1})
    if not Z or not K: continue
    G,GK=corr(K),corr(KB); term=[GK[0,z]*G[z,y] for z in Z]
    if ctl: term=term[1:] if len(term)>1 else term
    r=sum(term); used+=1; big=max(big,G[0,y]/max(r,1e-300)); bad+=not G[0,y]<=r*(1+1e-9)+1e-12
print("graphs",used,"violations",bad,"largest ratio %.4f"%big); print("RESULT","OK" if bad==0 else "FAIL"); sys.exit(bad>0)
