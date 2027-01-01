# Interlaced star: a core (unit cube, resistivity 1), each of n contacts joined to it by m arms at m random places of its surface; insulating elsewhere; arms carry the current shares w.
import sys; sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__))); import numpy as np, itertools
def oned(N):
    h=1/N; K=(np.diag(np.r_[1,2*np.ones(N-1),1])-np.diag(np.ones(N),1)-np.diag(np.ones(N),-1))/h; m=h*np.r_[.5,np.ones(N-1),.5]; w,U=np.linalg.eigh(K/np.sqrt(m)[:,None]/np.sqrt(m)[None]); return np.maximum(w,0),U/np.sqrt(m)[:,None]
N=14; w,U=oned(N); lam=(w[:,None,None]+w[None,:,None]+w[None,None,:]).ravel(); lam[0]=np.inf
I=np.stack(np.meshgrid(*[np.arange(N+1)]*3,indexing='ij'),-1).reshape(-1,3); sf=I[((I==0)|(I==N)).any(1)]; F=np.einsum('pa,pb,pc->pabc',U[sf[:,0]],U[sf[:,1]],U[sf[:,2]]).reshape(len(sf),-1)/np.sqrt(lam); g=F@F.T; del F
for n in (4,6,8):
    for m in (1,2,4,8,16,32,64,128):
        if n*m>len(sf): continue
        out=[]
        for d in (0.,.2):
            M=[];E=[]
            for seed in range(40):
                r=np.random.default_rng(seed); p=r.permutation(len(sf))[:n*m].reshape(n,m); W=1+d*r.uniform(-1,1,(n,m)); W/=W.sum(1)[:,None]; G=np.einsum('ia,iajb,jb->ij',W,g[p][:,:,p].reshape(n,m,n,m),W)
                M.append(max(abs(G[a,c]-G[b,c]-G[a,e]+G[b,e]) for a,b,c,e in itertools.permutations(range(n),4))); E.append(max(G[a,a]+G[b,b]-2*G[a,b] for a,b in itertools.combinations(range(n),2)))
            out.append("shares +-%d%%: largest reading %.4f, bound 2E %.3f"%(100*d,np.median(M),2*np.median(E)))
        print("n=%d arms per contact %3d | "%(n,m)+" | ".join(out),flush=True)
