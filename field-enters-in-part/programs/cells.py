# FLOATING POINT. The constant C_1: one flux quantum per square of side s (s real), uniform field in the background, the quantum on the lattice face at the centre.
# Continuum field with no tangential part on the edges, integrated along the lattice bonds; torus of L sites, m x m squares, s = L/m.
import numpy as np, resource
def layer(L,m):
    s=L/m; K=int(min(1400,100*s)); k=np.arange(K)*np.pi/s; T=np.zeros((2,L,L)); beta=2*np.pi/s**2
    for a in range(m):
        for b in range(m):
            f0=[int(np.floor((a+.5)*s)),int(np.floor((b+.5)*s))]; u=[f0[0]-a*s,f0[1]-b*s]                           # face in the coordinates of the square
            av=[np.where(k>0,(np.sin(k*(x+1))-np.sin(k*x))/np.where(k>0,k,1),1.) for x in u]; n=np.where(np.arange(K)>0,2,1)/s
            rho=-2*np.pi*np.outer(av[0]*n,av[1]*n); rho[0,0]=0; q=k[:,None]**2+k[None]**2; q[0,0]=1; chi=-rho/q; chi[0,0]=0     # Laplace chi = rho, cosine modes
            g=np.arange(L+1); cl=lambda x,o:np.clip(x-o*s,0,s)
            # bond in direction 1 from (i,j): a_1 = -d_2 chi; only the part inside the square
            i0=cl(g[:-1],a); i1=cl(g[1:],a); y=g[:-1]-b*s; ins=(y>=0)&(y<s); si=np.where(k[:,None]>0,(np.sin(np.outer(k,i1))-np.sin(np.outer(k,i0)))/np.where(k>0,k,1)[:,None],i1-i0)
            T[0]+=(si.T@chi@(k[:,None]*np.sin(np.outer(k,y))))*ins[None]
            j0=cl(g[:-1],b); j1=cl(g[1:],b); x=g[:-1]-a*s; ins=(x>=0)&(x<s); sj=np.where(k[:,None]>0,(np.sin(np.outer(k,j1))-np.sin(np.outer(k,j0)))/np.where(k>0,k,1)[:,None],j1-j0)
            T[1]-=((k[:,None]*np.sin(np.outer(k,x))).T@chi@sj)*ins[:,None]
    c=T[0]+np.roll(T[1],-1,0)-np.roll(T[0],-1,1)-T[1]; r=np.abs(np.exp(1j*(c-beta))-1).max()                                  # curl = beta mod 2 pi on every face
    return beta,np.sum(1-np.cos(T))/L**2,r
best=0; rot=6**.5/4; raw={}
for L,m in ((5,2),(8,3),(3,1),(7,2),(4,1),(9,2),(5,1),(11,2),(6,1),(13,2),(8,1),(12,1),(16,1),(20,1)):
    b,e,r=layer(L,m); c=e/(b*np.log(9/b)); best=max(best,c); raw[L/m]=e/b; assert r<.06; print('s %5.2f beta %.3e cost/(beta log(9/beta)) %.4f, times sqrt(6)/4: %.4f, curl error %.0e'%(L/m,b,c,c*rot,r))
print('largest %.4f; limit for small fields 1/4; so C_1 = (sqrt(6)/4) x largest = %.3f; peak MB %.0f'%(best,best*rot,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
print('CONTROL a price without the logarithm: cost/beta is %.3f at s = 3 and %.3f at s = 20, so a bound C beta with the constant of s = 3 FAILS'%(raw[3.],raw[20.])); assert raw[20.]>2*raw[3.]
print('RESULT: all passed')
