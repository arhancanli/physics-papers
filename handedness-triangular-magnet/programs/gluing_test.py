# test of the gluing lemma (Lemma 4.1) on classical configurations: fractal walls, corners, nested walls, vortices, islands
# usage: python3 gluing_test.py SEED DELTA CONFIGURATIONS BLOCKS SIDE      last line must start with RESULT ok
import numpy as np, sys, math
from collections import deque
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 0)
Delta=float(sys.argv[2]) if len(sys.argv)>2 else 0.0; g=1-Delta
l=int(sys.argv[5]) if len(sys.argv)>5 else 80; m=int(sys.argv[4]) if len(sys.argv)>4 else 11; L=l*m; w=9; d0min=2
R=l-w-3                                     # offsets d0 in d0min..d0min+R-1, band d0<d<d0+w <= l-1
n=R/w; eg=g*l/40.0; s=1.0
sig=2*sum(1/j for j in range(1,w+1,2))
x1,x2=np.meshgrid(np.arange(L),np.arange(L),indexing="ij"); col=(x1-x2)%3
def tri(v):                                  # energies of the two triangles of the cells x (L-1)^2
    a=v[:-1,:-1];b=v[1:,:-1];c=v[:-1,1:];d=v[1:,1:]
    def e(p,q,r):
        S=p+q+r; return .25*(S[...,0]**2+S[...,1]**2+Delta*S[...,2]**2+(1-Delta)*(p[...,2]**2+q[...,2]**2+r[...,2]**2))
    return np.stack([e(a,b,c),e(b,d,c)],-1)
def cross(p,q): return p[...,0]*q[...,1]-p[...,1]*q[...,0]
def sign(v):                                 # +1/-1 good triangle with handedness, 0 bad
    a=v[:-1,:-1];b=v[1:,:-1];c=v[:-1,1:];d=v[1:,1:]
    E=tri(v); out=np.zeros(E.shape,int)
    # colours: a:c, b:c+1, c:c+2 ; cyclic order a->b->c. second: b:c+1, c:c+2, d:c ; order d->b->c
    for k,(p,q,r) in enumerate(((a,b,c),(d,b,c))):
        S=np.stack([cross(p,q),cross(q,r),cross(r,p)],-1); pos=(S>0).all(-1); neg=(S<0).all(-1); good=E[...,k]<g/4
        assert not (good&~pos&~neg).any(); out[...,k]=np.where(good,np.where(pos,1,-1),0)
    return E,out
def make(kind):
    X=(x1+x2/2); Y=x2*3**.5/2; c0=np.array([L*.75,L*.433])
    chi=np.ones((L,L),int); r=np.hypot(X-c0[0],Y-c0[1]); th=np.zeros((L,L))
    if kind=="fractal":                      # clusters of a coarse random field, several scales
        f=0
        for q in (4,8,16,40,120):
            z=rng.normal(size=(L//q+2,L//q+2)); f=f+np.kron(z,np.ones((q,q)))[:L,:L]*q**.35
        chi=np.where(f>rng.uniform(-.5,.5)*f.std(),1,-1)
    if kind=="nested":
        for rr in np.sort(rng.uniform(30,L*.45,size=6)): chi=np.where(r<rr,-chi,chi)
    if kind=="corners":
        for _ in range(14):
            a,b=rng.integers(0,L-30,2); u,h=rng.integers(3,260,2); chi[a:a+u,b:b+h]*=-1
    if kind=="thin":
        for _ in range(12):
            a=rng.integers(0,L); chi[a:a+rng.integers(1,4),rng.integers(0,L//2):rng.integers(L//2,L)]*=-1
        for _ in range(4):
            a=rng.integers(0,L); chi[:,a:a+2]*=-1
    if kind=="islands":
        for _ in range(60):
            a,b=rng.integers(0,L-6,2); chi[a:a+rng.integers(1,4),b:b+rng.integers(1,4)]*=-1
    th=rng.uniform(0,2*np.pi)+rng.uniform(-1,1)*2*np.pi*X/L+rng.uniform(-1,1)*2*np.pi*Y/L
    for _ in range(rng.integers(0,4)):       # vortices, some on walls
        if rng.random()<.6:
            W=np.argwhere(np.abs(np.diff(chi,axis=0))[:,:-1]>0)
            p=W[rng.integers(len(W))] if len(W) else rng.integers(0,L,2)
        else: p=rng.integers(0,L,2)
        th=th+rng.choice([-1,1])*np.arctan2(Y-(p[1]+.31)*3**.5/2,X-(p[0]+.3+(p[1]+.31)/2))
    if rng.random()<.5: th=th*np.where(chi>0,1,rng.choice([-1,1]))+np.where(chi>0,0,rng.uniform(0,6))
    ph=2*np.pi*col/3*chi+th+rng.normal(size=(L,L))*rng.choice([0,.003,.006]); z=np.clip(rng.normal(size=(L,L))*rng.choice([0,.003,.006]),-.9,.9)
    return np.stack([np.sqrt(1-z*z)*np.cos(ph),np.sqrt(1-z*z)*np.sin(ph),z],-1)
def blocks(A): return A[:(L//l)*l,:].reshape(m,l,m,l).sum((1,3))
def full(cells,fill=0):
    P=np.full((L,L),fill,float); P[:-1,:-1]=cells; return P
NB=[(a,b) for a in(-1,0,1) for b in(-1,0,1) if (a,b)!=(0,0)]
def comps(mask,nb):
    lab=-np.ones(mask.shape,int); k=0
    for i in np.argwhere(mask):
        i=tuple(i)
        if lab[i]>=0: continue
        lab[i]=k; q=deque([i])
        while q:
            u=q.popleft()
            for d in nb:
                y=(u[0]+d[0],u[1]+d[1])
                if 0<=y[0]<mask.shape[0] and 0<=y[1]<mask.shape[1] and mask[y] and lab[y]<0: lab[y]=k; q.append(y)
        k+=1
    return lab,k
worst=0; ntop=0; stat=[]
for trial in range(int(sys.argv[3]) if len(sys.argv)>3 else 30):
    kind=rng.choice(["fractal","nested","corners","thin","islands"]); v=make(kind); E,sg=sign(v)
    EB=blocks(full(E.sum(-1))); nb=blocks(full((sg==0).sum(-1)))
    G=np.zeros((m,m),bool); 
    for _ in range(rng.integers(1,5)): G[tuple(rng.integers(0,m,2))]=True   # U = up to four random blocks
    while True:
        D=np.zeros_like(G)
        for i,j in np.argwhere(G): D[max(0,i-1):i+2,max(0,j-1):j+2]=True
        add=D&~G&(EB>=eg)
        if not add.any(): break
        G|=add
    V=D; C=V&~G; O=~V; assert (nb[C]<=4*EB[C]/g+1e-9).all()
    if C.any(): assert nb[C].max()<=l/10
    # sign of collar blocks from free rows/columns
    s_b=np.zeros((m,m),int)
    for i,j in np.argwhere(C):
        S=sg[l*i:min(l*i+l,L-1),l*j:min(l*j+l,L-1)]; free=[S[a] for a in range(S.shape[0]) if (S[a]!=0).all()]+[S[:,a] for a in range(S.shape[1]) if (S[:,a]!=0).all()]
        vals={int(t.flat[0]) for t in free}|{int(t.flat[-1]) for t in free}; assert len(vals)==1; s_b[i,j]=vals.pop()
    for i,j in np.argwhere(C):
        for a,b in((1,0),(0,1)):
            if i+a<m and j+b<m and C[i+a,j+b]: assert s_b[i,j]==s_b[i+a,j+b]
    lw,kw=comps(V,[(1,0),(-1,0),(0,1),(0,-1)]); lo,ko=comps(O,NB)
    # solve f(O)*s(w)=t(W) on the adjacency graph
    adj={}
    for i,j in np.argwhere(C):
        for a,b in NB:
            y=(i+a,j+b)
            if 0<=y[0]<m and 0<=y[1]<m and O[y]:
                key=(lw[i,j],lo[y]); assert adj.setdefault(key,s_b[i,j])==s_b[i,j]
    assert len(adj)<=kw+ko-1 or not adj
    f=np.zeros(ko,int); t=np.zeros(kw,int)
    for r0 in range(kw):
        if t[r0]: continue
        t[r0]=1; q=deque([("W",r0)])
        while q:
            a,b=q.popleft()
            for (W_,O_),ss in adj.items():
                if a=="W" and W_==b:
                    val=ss*t[b]
                    if f[O_]==0: f[O_]=val; q.append(("O",O_))
                    assert f[O_]==val
                if a=="O" and O_==b:
                    val=ss*f[b]
                    if t[W_]==0: t[W_]=val; q.append(("W",W_))
                    assert t[W_]==val
    f[f==0]=1; ntop=max(ntop,kw+ko)
    # distance to O (max norm)
    Os=np.kron(O,np.ones((l,l),bool)); Vs=~Os; d=np.where(Os,0,10**6)
    if O.any():
        cur=Os.copy()
        for k in range(1,l+2):
            nx=cur.copy()
            for a,b in NB:
                sh=np.zeros_like(cur); sh[max(0,a):L+min(0,a),max(0,b):L+min(0,b)]=cur[max(0,-a):L+min(0,-a),max(0,-b):L+min(0,-b)]; nx|=sh
            d[nx&~cur]=k; cur=nx
    tW=np.kron(np.where(V,t[lw],0),np.ones((l,l),int)); sB=np.kron(s_b,np.ones((l,l),int)); fO=np.kron(np.where(O,f[lo] if ko else 0,0),np.ones((l,l),int))
    F1=np.where(Os,fO,np.where(d<=l,tW*sB,1)); assert (F1!=0).all()
    v1=v.copy(); v1[F1<0]*=np.array([1,-1,-1])
    E1,sg1=sign(v1); tgt=np.where(Os,0,tW)
    # islands F: sites in a good triangle of wrong sign and in none of right sign (right sign = t(W))
    ps=np.zeros((L,L),bool); ns=np.zeros((L,L),bool)
    for k,off in enumerate((((0,0),(1,0),(0,1)),((1,0),(1,1),(0,1)))):
        for a,b in off:
            T=tgt[a:L-1+a,b:L-1+b]; ps[a:L-1+a,b:L-1+b]|=(sg1[...,k]*T>0); ns[a:L-1+a,b:L-1+b]|=(sg1[...,k]*T<0)
    zone=Vs&(d>=2)&(d<=l); F=ns&~ps&zone
    FB=F.reshape(m,l,m,l).sum((1,3)); assert (FB[C]<=np.where(nb[C]>0,(nb[C]+1)**2,0)).all()
    vt=v1.copy(); vt[F]*=np.array([1,-1,-1]); Et,sgt=sign(vt)
    Tc=tgt[:-1,:-1]; zc=np.maximum.reduce([d[:-1,:-1],d[1:,:-1],d[:-1,1:],d[1:,1:]])<=l-1; zc&=np.minimum.reduce([d[:-1,:-1],d[1:,:-1],d[:-1,1:],d[1:,1:]])>=2
    dirty=((sgt*Tc[...,None]<=0)&zc[...,None]).sum(); assert dirty<=5.5*nb[C].sum()+1e-9
    ang=2*np.pi*col/3*np.where(tW==0,1,tW)
    EC=EB[C].sum(); EG=EB[G].sum(); tot=E.sum(); res=[]
    bound=(sig/(g*n)*(49.5*(1+s)+3)+216*(eg+.75*g)/(g*g*R))*EC+6*sig*(1+1/s)*(l/w)**2/n*C.sum()-EG
    for rep in range(12):
        d0=d0min+rng.integers(0,R); al=rng.uniform(0,2*np.pi); chi=np.clip(1-(d-d0)/w,0,1)
        b=np.where((d>d0)[...,None],vt,v1); c,s_=np.cos(ang),np.sin(ang)
        br=np.stack([c*b[...,0]+s_*b[...,1],-s_*b[...,0]+c*b[...,1],b[...,2]],-1)
        p=chi[...,None]*br+(1-chi)[...,None]*np.array([np.cos(al),np.sin(al),0]); u=p/np.linalg.norm(p,axis=-1,keepdims=True)
        vn=np.stack([c*u[...,0]-s_*u[...,1],s_*u[...,0]+c*u[...,1],u[...,2]],-1); vn=np.where((d<=d0)[...,None],v1,vn)
        En=tri(vn); keep=(np.maximum.reduce([d[:-1,:-1],d[1:,:-1],d[:-1,1:],d[1:,1:]])<=d0); assert np.abs((En-E)[keep]).max(initial=0)<1e-9
        res.append(En.sum()-tot)
    stat.append((str(kind),int(G.sum()),kw,ko,round(EG,1),round(EC,1),round(np.mean(res),1),round(bound,1)))
    if np.mean(res)>bound+1e-6:
        print("FAIL",stat[-1],"min,max res",min(res),max(res),"islands",F.sum(),"n",n,"sig",sig,"eg",eg); mid=np.clip(d,0,l+5); print("new energy by layer",[(k,round(En.sum(-1)[mid[:-1,:-1]==k].sum(),1),round(E.sum(-1)[mid[:-1,:-1]==k].sum(),1)) for k in range(0,l+6,6)],d0); break
ratio=max((q[6]+q[4])/(q[7]+q[4]) for q in stat if q[7]+q[4]>0)
print('kind, blocks in Gamma, components of V, of O, E(Gamma), E(C), mean change of energy, bound')
for q in stat[:14]: print(*[x if isinstance(x,(int,str)) else round(float(x),1) for x in q])
print("RESULT ok configurations",len(stat),"largest cost/bound %.3f"%ratio,"max number of components",ntop,"Gamma with several blocks",sum(q[1]>1 for q in stat),"max comps V,O",max(q[2] for q in stat),max(q[3] for q in stat))
