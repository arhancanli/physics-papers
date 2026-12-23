# kappa of Lemma 6.1, program 2: real coordinates, numpy bit tables, integer arithmetic rounded upwards.
import numpy as np, itertools, math, sys
rt=math.sqrt(3)/2
pts=[(a+b/2,b*rt) for a in range(-5,6) for b in range(-5,6)]
dist=lambda p,q:math.hypot(p[0]-q[0],p[1]-q[1])
nb=lambda p:[q for q in pts if abs(dist(p,q)-1)<1e-6]
O=[p for p in pts if dist(p,(0,0))<1e-6][0]
ball=[O]+nb(O); win=list(ball)
for p in ball:
    for q in nb(p):
        if q not in win: win.append(q)
assert len(win)==19
tri=[t for t in itertools.combinations(range(19),3) if all(abs(dist(win[a],win[b])-1)<1e-6 for a,b in itertools.combinations(t,2))]
assert len(tri)==24
N=1<<19; c=np.arange(N,dtype=np.int64); bit=[((c>>i)&1).astype(np.int8) for i in range(19)]
occ=[bit[a]+bit[b]+bit[d] for a,b,d in tri]; bad=[o!=1 for o in occ]
at=[[j for j,t in enumerate(tri) if u in t] for u in range(19)]
touch=[[k for k,s in enumerate(tri) if k!=j and set(s)&set(t)] for j,t in enumerate(tri)]
def run(parity=True,power=2):
    comp=[bad[j].copy() if 0 in tri[j] else np.zeros(N,bool) for j in range(24)]
    while True:
        new=[comp[j]|(bad[j]&np.logical_or.reduce([comp[k] for k in touch[j]])) for j in range(24)]
        if all((x==y).all() for x,y in zip(new,comp)): break
        comp=new
    beta=[sum(comp[j].astype(np.int64) for j in at[u]) for u in range(19)]
    if parity:
        beta=[np.where(b==1,2,b) for b in beta]
        beta=[np.where((b%2==1)&(bit[u]==0),b+1,b) for u,b in enumerate(beta)]
    g=[b**power for b in beta]
    tot=np.zeros(N,np.int64); SC=1<<40
    for j,t in enumerate(tri):
        S=np.zeros(N,np.int64)
        for u in range(19):
            if min(dist(win[u],win[x]) for x in t)<1.01: S+=g[u]
        w=(occ[j]==1)|(occ[j]==2); ok=w&(S>0)
        tot[ok]+=-((-SC*g[0][ok])//S[ok])          # rounded up
    F=sum(np.where(comp[j],(occ[j].astype(np.int64)-1)**2,0) for j in at[0])
    m=F>0; r=3*tot[m]/(F[m]*SC); i=int(np.argmax(r)); return float(r.max()), int(c[m][i])
k,i=run(); print("RESULT kappa (upward rounded) = %.6f pattern %d"%(k,i)); print("without the lower bounds for unseen b_v: %.6f"%run(parity=False)[0])
# lemma: the number of bad triangles at a site is never 1, and is even at an empty site (exhaustion over the window)
b0=sum(bad[j].astype(int) for j in at[0]); print("RESULT lemma: never 1:",bool((b0!=1).all()),"; even at empty sites:",bool((b0[bit[0]==0]%2==0).all()))
