# Plane-wave model of curl(eta curl H) = lam H, eta = sum_s c_s F_s (diamond symmetry Fd-3m, origin at the bond centre)
# units: x in a/(2 pi), G integer vectors of equal parity, k in 2 pi/a, lam = (omega a / 2 pi c)^2
import numpy as np, itertools
def rots():
    out=[]
    for p in itertools.permutations(range(3)):
        for s in itertools.product((1,-1),repeat=3):
            M=np.zeros((3,3),int)
            for i in range(3): M[i,p[i]]=s[i]
            out.append(M)
    return out
OH=rots()
def is_td(M):  # full tetrahedral group about an atom: signed permutations with even number of minus signs
    return (M<0).sum()%2==0
TD=[M for M in OH if is_td(M)]
def star(G):
    """dict G' -> real coefficient of e^{iG'x} of the invariant real function of the star of G (None if extinct)"""
    G=np.array(G); d={}
    for M in TD:
        g=M@G; ph=np.exp(-1j*np.pi*g.sum()/4)
        d[tuple(g)]=d.get(tuple(g),0)+ph; d[tuple(-g)]=d.get(tuple(-g),0)+ph
    v=max(d.values(),key=abs)
    if abs(v)<1e-9: return None
    r={g:(z/v) for g,z in d.items()}
    assert all(abs(z.imag)<1e-9 and abs(abs(z)-1)<1e-9 for z in r.values()),(G,r)
    s=r[tuple(sorted(r)[-1])].real
    return {g:int(round(z.real*s)) for g,z in r.items()}
def stars(gmax2):
    seen={};L=[]
    n=int(gmax2**.5)+1
    for h in range(n+1):
        for k in range(h+1):
            for l in range(k+1):
                if (h-k)%2 or (k-l)%2: continue
                if h*h+k*k+l*l>gmax2: continue
                s=star((h,k,l))
                if s is not None: L.append(((h,k,l),s))
    L.sort(key=lambda t:(sum(x*x for x in t[0]),t[0]))
    return L
def gset(R,k=(0,0,0)):
    n=int(R)+2;r=np.arange(-n,n+1)
    g=np.array(np.meshgrid(r,r,r,indexing='ij')).reshape(3,-1).T
    g=g[((g[:,0]-g[:,1])%2==0)&((g[:,1]-g[:,2])%2==0)]
    d=((g+np.array(k))**2).sum(1); o=np.argsort(d,kind='stable'); g=g[o]; d=d[o]
    return g[d<=R*R]
def table(st,c):
    m=max(max(abs(x) for x in g) for _,s in st for g in s); T=np.zeros((2*m+1,)*3)
    for (name,s),ci in zip(st,c):
        for g,v in s.items(): T[g[0]+m,g[1]+m,g[2]+m]+=ci*v
    return T,m
def tmat(T,m,g1,g2):
    d=g1[:,None,:]-g2[None,:,:]; ok=(abs(d)<=m).all(2); d=np.where(ok[...,None],d,0)+m
    return np.where(ok,T[d[...,0],d[...,1],d[...,2]],0.)
def frame(g,k):
    q=g+np.array(k,float); n=np.sqrt((q*q).sum(1)); u=q/n[:,None]
    a=np.zeros_like(u); a[np.arange(len(u)),abs(u).argmin(1)]=1
    e1=np.cross(u,a); e1/=np.sqrt((e1*e1).sum(1))[:,None]; e2=np.cross(u,e1)
    return n,np.stack([n[:,None]*e2,-n[:,None]*e1],1)   # b[G,i,:]=q x e_i
def amat(Tm,b1,b2):
    B=np.einsum('gix,hjx->gihj',b1,b2)*Tm[:,None,:,None]
    return B.reshape(2*len(b1),2*len(b2))
def realspace(st,n):
    # values of every star function on an n^3 grid of the primitive cell
    a=np.array([[0,1,1],[1,0,1],[1,1,0]])*np.pi
    f=np.array(np.meshgrid(*[np.arange(n)/n]*3,indexing='ij')).reshape(3,-1).T@a
    P=[]
    for name,s in st:
        g=np.array(list(s)); v=np.array([s[tuple(x)] for x in g]); P.append(np.cos(f@g.T)@v)
    return np.array(P).T,f
def ibz(n):
    # x>=y>=z>=0, x<=1, x+y+z<=3/2, spacing 1/n, Gamma excluded
    return [np.array((x,y,z))/n for x in range(n+1) for y in range(x+1) for z in range(y+1) if x+y+z<=1.5*n and x>0]
