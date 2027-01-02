# Inequality (4) in the form (2) for units with six states: chain, ring, star, triangle with a tail, random couplings of the bonds,
# random energies on the units, chemical potential on the pair side. Floating point.
import os
for k in ("OMP_NUM_THREADS","VECLIB_MAXIMUM_THREADS","OPENBLAS_NUM_THREADS"): os.environ[k]="2"
import numpy as np, scipy.sparse as sp, resource
from scipy.sparse.csgraph import connected_components
bad=0
def check(name,cond,info=""):
    global bad; bad+=not cond; print(("ok   " if cond else "FAIL ")+name+(": "+info if info else ""),flush=True)
def end():
    import resource,sys; print("peak memory %.0f MB"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=="darwin" else 1e3))); print("ALL OK" if not bad else "FAILED"); sys.exit(bad>0)
rng=np.random.default_rng(3); Ts=[.1,.2,.4,.8,1.5,3.]
ch=np.diag([0,0,0,0,1.,-1.]); sv=np.eye(6)
def e(i,j): return np.outer(sv[i],sv[j])
n=[e(0,1)+e(1,0)]; B=e(4,0)+e(0,5)   # B = raises the charge: D*/sqrt2
def op(ms,L):
    o=sp.identity(1,format="csr")
    for x in range(L): o=sp.kron(o,sp.csr_matrix(ms.get(x,np.eye(6))),format="csr")
    return o
def run(L,edges,Vs,Vc,Dspin,Dpair,mu,pairs):
    H=sp.csr_matrix((6**L,6**L))
    for (x,y),w in edges: 
        for c in (1,2,3): m=e(0,c)+e(c,0); H=H-w*Vs*op({x:m,y:m},L)
        H=H-w*Vc*(op({x:B,y:B.T},L)+op({x:B.T,y:B},L))
    for x in range(L): H=H+op({x:np.diag([0]+[Dspin[x]]*3+[Dpair[x]-2*mu,Dpair[x]+2*mu])},L)
    H=H.tocsr(); H.eliminate_zeros(); nc,lab=connected_components(H,directed=False); ob=[]
    for (x,y),d in pairs: ob+=[op({x:n[0],y:n[0]},L),.5*(op({x:B,y:B.T},L)+op({x:B.T,y:B},L))]
    E=[];V=[[] for _ in ob]
    for c in range(nc):
        ix=np.where(lab==c)[0]; w,u=np.linalg.eigh(H[ix][:,ix].toarray()); E.append(w)
        for k,o in enumerate(ob): V[k].append(np.einsum("ij,ij->j",u,o[ix][:,ix]@u))
    E=np.concatenate(E);V=[np.concatenate(v) for v in V]; res=[]
    for T in Ts:
        w=np.exp(-(E-E.min())/T); w/=w.sum(); res.append([float(w@v) for v in V])
    return np.array(res)
G={"chain 4":(4,[(0,1),(1,2),(2,3)],{(0,1):1,(0,2):2,(0,3):3}),"ring 4":(4,[(0,1),(1,2),(2,3),(3,0)],{(0,1):1,(0,2):2}),"triangle + tail":(4,[(0,1),(1,2),(0,2),(2,3)],{(0,1):1,(0,3):2}),"star 4":(4,[(0,1),(0,2),(0,3)],{(0,1):1,(1,2):2}),"edge":(2,[(0,1)],{(0,1):1})}
for name,(L,ed,pr) in G.items():
    w=[-9,-9]; lo=9; tight=0
    for trial in range(5):
        r=rng.choice([.3,.7,.95,1.]); wt=rng.uniform(.3,1.5,len(ed)); Ds=rng.uniform(-.5,.5,L); add=rng.uniform(0,1,L); mu=rng.uniform(0,1.2)
        a=run(L,list(zip(ed,wt)),1,r,Ds,Ds+add,0.,list(pr.items())); b=run(L,list(zip(ed,wt)),r,1,Ds+add,Ds,mu,list(pr.items()))
        for k,d in enumerate(pr.values()):
            w[0]=max(w[0],(a[:,2*k+1]-r**d*a[:,2*k]).max()); w[1]=max(w[1],(b[:,2*k]-r**d*b[:,2*k+1]).max()); lo=min(lo,a.min(),b.min()); tight=max(tight,(a[:,2*k+1]/(r**d*a[:,2*k])).max())
    check(name,max(w)<1e-10 and lo>-1e-12,"excess %.1e and, pairs strong, %.1e; smallest correlation %.1e; largest ratio to the bound %.3f"%(w[0],w[1],lo,tight))
L,ed,pr=G["ring 4"]; a=run(L,[(x,1.) for x in ed],1,.8,[0]*4,[-3]*4,0.,list(pr.items())); w=max((a[:,2*k+1]/(.8**d*a[:,2*k])).max() for k,d in enumerate(pr.values())); check("control: pairs cheaper on the unit by 3, must fail",w>100,"ratio to the bound %.0f"%w)
a=run(L,[(x,1.) for x in ed],1,.8,[0]*4,[0]*4,1.2,list(pr.items())); w=max((a[:,2*k+1]/(.8**d*a[:,2*k])).max() for k,d in enumerate(pr.values())); check("control: chemical potential 1.2 with strong spins, must fail",w>100,"ratio to the bound %.1e"%w)
end()
