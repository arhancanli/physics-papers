# the one-particle matrix h = i*A of (1.2) in the real (Majorana) basis, A real antisymmetric; signs sg[x,y,d], d=0: bond to x+1, d=1: bond to y+1
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
Az=np.array([[0,1.],[-1,0]]); Ax=np.array([[-.5,.5],[-.5,.5]]); Ay=np.array([[0,1.],[0,0]])
class Model:
    def __init__(s,L1,L2=None,m=1.,seed=0,perturbation=0.):
        s.L1,s.L2=L1,L2 or L1; s.sg=np.ones((s.L1,s.L2,2)); s.m=m*np.ones((s.L1,s.L2)); s.p=perturbation
        rng=np.random.default_rng(seed); s.R=[rng.uniform(-1,1,(s.L1,s.L2,2,2)) for _ in range(3)]
    def index(s,x,y): return (x%s.L1)+s.L1*(y%s.L2)
    def A(s):
        R=[];C=[];V=[]; X,Y=np.meshgrid(np.arange(s.L1),np.arange(s.L2),indexing="ij"); i=s.index(X,Y).ravel()
        def add(a,b,M):                                             # M: array (N,2,2)
            for p in range(2):
                for q in range(2): R.append(2*a+p);C.append(2*b+q);V.append(M[:,p,q]); 
        def pair(a,b,M): add(a,b,M); add(b,a,-np.transpose(M,(0,2,1)))
        one=np.ones(len(i)); add(i,i,s.m.ravel()[:,None,None]*Az)
        gx,gy=s.sg[:,:,0],s.sg[:,:,1]
        pair(s.index(X+1,Y).ravel(),i,gx.ravel()[:,None,None]*Ax); pair(s.index(X,Y+1).ravel(),i,gy.ravel()[:,None,None]*Ay)
        if s.p:                                                     # gauge covariant random hopping to second neighbours; conserves the fluxes
            u=(gx*np.roll(gy,-1,0)+gy*np.roll(gx,-1,1))/2; r=[a.reshape(-1,2,2) for a in s.R]
            pair(s.index(X+1,Y+1).ravel(),i,s.p*u.ravel()[:,None,None]*r[0]); pair(s.index(X+2,Y).ravel(),i,s.p*(gx*np.roll(gx,-1,0)).ravel()[:,None,None]*r[1]); pair(s.index(X,Y+2).ravel(),i,s.p*(gy*np.roll(gy,-1,1)).ravel()[:,None,None]*r[2])
        n=2*s.L1*s.L2; return sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C))),shape=(n,n))
    def flux(s): g=s.sg; return (g[:,:,0]*np.roll(g[:,:,0],-1,1)*g[:,:,1]*np.roll(g[:,:,1],-1,0))<0
def dense(M): return 1j*M.A().toarray()
def low(A,k):                                                       # the k smallest |E| and orthonormal real vectors
    K=(A.T@A).tocsc(); w,v=sla.eigsh(K,k=k,sigma=-.05,which="LM"); o=np.argsort(w); return np.sqrt(np.maximum(w[o],0)),v[:,o]
def polar(Q,F): u,s,vt=np.linalg.svd(Q@(Q.T@F),full_matrices=False); return u@vt
def walk(p,*steps):                                                 # plaquette path
    P=[p]
    for dx,dy in steps:
        for _ in range(abs(dx)+abs(dy)): x,y=P[-1]; P.append((x+int(np.sign(dx)),y+int(np.sign(dy))))
    return P
def bonds(path):                                                    # bonds crossed by a plaquette path
    out=[]
    for (a,b),(c,d) in zip(path[:-1],path[1:]): out.append((max(a,c),b,1) if b==d else (a,max(b,d),0))
    return out
class Four:                                                         # four vortices at distance D, exchange of 1,2 or 2,3 along a rectangle of height up
    def __init__(s,L,D,up,**kw):
        s.M=M=Model(L,**kw); s.D,s.up=D,up; y0=max(2,L//4); s.P=P=[(2,y0),(2+D,y0),(2+2*D,y0),(2+2*D,y0+D+3)]
        for x,y,d in bonds(walk(P[0],(D,0)))+bonds(walk(P[2],(0,D+3))): M.sg[x%L,y%L,d]*=-1
        assert {tuple(p) for p in np.argwhere(M.flux())}=={(a%L,b%L) for a,b in P}; s.sg0=M.sg.copy(); s.levels,v=low(M.A(),6); F=v[:,:4]
        X,Y=np.meshgrid(np.arange(L),np.arange(L),indexing="ij"); per=lambda a:np.abs((a+L//2)%L-L//2); G=[]
        for a,b in P: d=np.maximum(per(X-a),per(Y-b)).T.ravel(); u,sv,vt=np.linalg.svd(F[np.repeat(d<=1,2)]); G.append(vt[0])
        u,sv,vt=np.linalg.svd(np.array(G).T); s.F=F@(u@vt)          # real basis, one vector near each vortex
    def path(s,i): a,b=s.P[i],s.P[i+1]; D,up=s.D,s.up; return bonds(walk(a,(0,up)))+bonds(walk(b,(-D,0)))+bonds(walk((a[0],a[1]+up),(D,0),(0,-up)))
    def close(s,i,F):                                               # the sites inside the path get the factor -1; checks that the signs return
        M=s.M; L=M.L1; a=s.P[i]; g=np.ones((L,L)); g[a[0]+1:a[0]+s.D+1,a[1]+1:a[1]+s.up+1]=-1; c=s.sg0.copy(); c[:,:,0]*=g*np.roll(g,-1,0); c[:,:,1]*=g*np.roll(g,-1,1)
        assert (c==M.sg).all(); return s.F.T@(F*np.repeat(g.T.ravel(),2)[:,None])
def swaps(R): return np.abs(R-np.round(R)).max()
