"""The surfaces of Section 5 of the paper, on the real lattice of tiles (triangular lattice, shared sites = edges) with the
sizes printed there, n=28, J=1.  Method: union of components, no stabiliser elimination.  State = sum of all patterns alpha0+z, z a cycle
(mod 2) of the graph of tiles with z.l = 0.  Two such states agree on a set Y of shared sites iff the cycles inside Y and the restrictions to Y
agree; the restrictions are fixed by: even boundary on every component of the rest, and z.l=0 if the rest has no cycle with odd z.l."""
import numpy as np,resource,sys
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components
n=28; phi=1.0; eps=1.4; R=[2*n,4*n]; RB=8.6*n
K=int(RB*1.2)+2; g=np.arange(-K,K+1); I,J=np.meshgrid(g,g,indexing='ij')
X=I+.5*J-.137; Y=J*np.sqrt(3)/2-.211; rr=np.hypot(X,Y); keep=rr<RB
idx=-np.ones(I.shape,np.int32); idx[keep]=np.arange(keep.sum()); V=int(keep.sum())
x,y,r=X[keep],Y[keep],rr[keep]; t=np.abs(np.arctan2(y,x)); a0=phi/2
eu=[];ev=[]
for di,dj in ((1,0),(0,1),(-1,1)):
    A=idx[max(0,-di):idx.shape[0]-max(0,di),0:idx.shape[1]-dj]; B=idx[max(0,di):idx.shape[0]-max(0,-di),dj:]
    m=(A>=0)&(B>=0); eu.append(A[m]);ev.append(B[m])
eu=np.concatenate(eu);ev=np.concatenate(ev)
def swaps(Rj):
    s=np.zeros(len(eu),bool)
    for sg in (1,-1):
        c,d=np.cos(a0+eps/2),sg*np.sin(a0+eps/2); su=c*y[eu]-d*x[eu]; sv=c*y[ev]-d*x[ev]; h=su*sv<0
        lam=np.where(h,su/np.where(su==sv,1,su-sv),0); px=x[eu]+lam*(x[ev]-x[eu]); py=y[eu]+lam*(y[ev]-y[eu]); rho=c*px+d*py
        s|=h&(rho>n)&(rho<Rj)
    return s
def graph(sw):
    """edges of the two sheets, tile p in sheet s has number p+V*s"""
    return np.concatenate((eu,eu+V)),np.concatenate((np.where(sw,ev+V,ev),np.where(sw,ev,ev+V)))
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20
    if m>280: sys.exit('STOP, peak MB %d'%m)
none=np.zeros(len(eu),bool); G={-1:graph(none),0:graph(swaps(R[0])),1:graph(swaps(R[1]))}
def comp(nodes,ed,w=None):
    u,v=ed; m=nodes[u]&nodes[v]; u,v=u[m],v[m]; M=2*V
    if w is not None: w=w[m]; u,v=np.concatenate((u,u+M)),np.concatenate((np.where(w,v+M,v),np.where(w,v,v+M))); M*=2
    guard(); return connected_components(coo_matrix((np.ones(len(u),np.int8),(u,v)),shape=(M,M)),directed=False)[1]
both=lambda f,h:np.concatenate((f,h)); F=np.zeros(V,bool); T=~F
arm=lambda a,b:(t>a0+eps/10)&(t<a0+.9*eps)&(r>a)&(r<b)
belt=(r>n/4)&(r<n/2)&(t>a0+eps/10)
def Pin(j): return (t<a0+eps/2)&(r>n)&(r<R[j])                      # taken from sheet 2
Il=(r<3*n/8)|((t<a0+.8*eps)&(r<1.25*n))                             # inside of the loop l, read in P'
def lcut(j):
    """edges of M_j that the loop l crosses: both tiles in P'_j, one of them inside l"""
    u,v=G[j]; P=both(~Pin(j),Pin(j)); inn=both(Il&~Pin(j),Il&Pin(j)); return P[u]&P[v]&(inn[u]!=inn[v])
def part(hole,ed,rim):
    c=comp(hole,ed)[rim]; return np.unique(c,return_inverse=True)[1].ravel(),len(np.unique(c))
def rimof(hole,ed):
    u,v=ed; q=np.zeros(2*V,bool); m=hole[u]&~hole[v]; q[u[m]]=1; m=hole[v]&~hole[u]; q[v[m]]=1; return q
def samepart(a,b): return a[1]==b[1]==len(set(zip(a[0],b[0])))
def odd(hole,j):
    c=comp(hole,G[j],lcut(j)); return bool((c[:2*V]==c[2*V:])[hole].any())
def step0(name,g1):
    hole=both(g1,T); ua,va=G[-1]; u,v=G[0]; Yv=~(hole[ua]&hole[va]); Yf=~(hole[u]&hole[v])
    sameY=np.array_equal(Yv,Yf) and np.array_equal(va[Yv],v[Yf]); rim=rimof(hole,G[-1]); p,q=part(hole,G[-1],rim),part(hole,G[0],rim)
    lY=int((lcut(0)&Yf).sum()); o=odd(hole,0)
    print('%-44s same Y %s, sites of l in Y %d, components at the rim %d / %d, odd cycle in the rest %s -> %s'%(name,sameY,lY,p[1],q[1],o,'EQUAL' if sameY and lY==0 and samepart(p,q) and o else 'DIFFERENT'))
step0('step 0, horseshoe',arm(n/4,8*n)|belt); step0('CONTROL arms without belt',arm(n/4,8*n)); step0('CONTROL belt cut by a second cone',arm(n/4,8*n)|(belt&(t<np.pi-.35)))
hole=both(arm(.75*R[0],2*R[1]),(r>.75*R[0])&(r<2*R[1])); (u0,v0),(u1,v1)=G[0],G[1]; Ya=~(hole[u0]&hole[v0]); Yb=~(hole[u1]&hole[v1])
sameY=np.array_equal(Ya,Yb) and np.array_equal(v0[Ya],v1[Yb]) and np.array_equal(lcut(0)[Ya],lcut(1)[Yb]); rim=rimof(hole,G[0]); p,q=part(hole,G[0],rim),part(hole,G[1],rim)
W=comp(~hole,G[1]); print('step 1: same Y and same l in Y %s, sites of l in G_1 %d, components at the rim %d / %d, pieces of W_1 %d -> %s'%(sameY,int(lcut(1)[~Yb].sum()),p[1],q[1],len(np.unique(W[~hole])),'EQUAL' if sameY and samepart(p,q) and not lcut(1)[~Yb].any() else 'DIFFERENT'))
S1=(t<a0+.7*eps)&(r>n/2)&(r<1.2*n); S2=(t<a0+.7*eps)&(r>.75*R[1])&(r<1.25*R[1]); Z=S1|S2; P=Pin(1); lift=np.arange(V)+V*P
code=np.sort(np.minimum(u1,v1).astype(np.int64)*(2*V)+np.maximum(u1,v1)); m=~(Z[eu]&Z[ev]); A,B=lift[eu[m]],lift[ev[m]]
key=np.minimum(A,B).astype(np.int64)*(2*V)+np.maximum(A,B); iso=bool((code[np.minimum(np.searchsorted(code,key),len(code)-1)]==key).all()); del code
Yn=np.zeros(2*V,bool); Yn[lift[~Z]]=1; rimp=np.zeros(V,bool); q=Z[eu]!=Z[ev]; rimp[eu[q]]=1; rimp[ev[q]]=1; rimp&=Z
c=comp(~Yn,G[1])[lift[rimp]]; c0=comp(both(Z,F),G[-1])[:V][rimp]
mm=(Il[eu]!=Il[ev]); ok=not (Z[eu[mm]]&Z[ev[mm]]).any() and Il[S1].all() and not Il[S2].any()
print("Section 5: P' without S1, S2 = plane without S1, S2: %s; components of the rest: plane %d, M_1 %d; l separates S1 from S2: %s -> %s (without the condition on l: %s)"%(iso,len(np.unique(c0)),len(np.unique(c)),ok,'EQUAL' if iso and ok and len(np.unique(c0))==2 and len(np.unique(c))==1 else 'DIFFERENT','EQUAL' if len(np.unique(c))==len(np.unique(c0)) else 'DIFFERENT'))
Kx,Ky=idx.shape; gp=np.stack(np.nonzero(keep),1)                  # grid position of a tile; idx numbers them in the same order
for j in (0,1):
    sw=swaps(R[j]); D=np.zeros((3,Kx,Ky),np.int8)-1                   # D[d][i,k]: site from tile (i,k) in direction d: -1 absent, 0, 1 crossed
    d=np.where(gp[ev,1]==gp[eu,1],0,np.where(gp[ev,0]==gp[eu,0],1,2)); D[d,gp[eu,0],gp[eu,1]]=sw
    a=(D[0][:-1,:],D[1][:-1,:],D[2][1:,:]); b=(D[2][1:,:-1],D[1][1:,:-1],D[0][:-1,1:])
    tri=co=0
    for q in (a,b):
        m=(q[0]>=0)&(q[1]>=0)&(q[2]>=0); tri+=int(m.sum()); co+=int(((q[0]^q[1]^q[2])[m]).sum())
    print('M_%d: points where the sheets meet %d, V-E+F = %d (two discs 2, minus one for each)'%(j,co,2*V-2*len(eu)+2*tri-co)); guard()
print('tiles',2*V,'sites',2*len(eu),'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20)
