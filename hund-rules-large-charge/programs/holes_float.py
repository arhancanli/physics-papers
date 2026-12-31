# Second program for two and three holes, FLOATING POINT, shares no code with the exact ones. usage: holes_float.py n two|three|order
# two: all levels from hole states, and the lowest energies once more with all N electrons (no particle-hole symmetry); order: energies e_l of the subshells
import sys, itertools, math, numpy as np
from functools import lru_cache
from scipy.special import eval_genlaguerre, gammaln
from math import factorial as F
f=[1.0*F(i) for i in range(120)]
@lru_cache(None)
def tj(a,b,c,x,y,z):   # 3j, integers
    if x+y+z or abs(x)>a or abs(y)>b or abs(z)>c or c<abs(a-b) or c>a+b: return 0.0
    s=0
    for t in range(max(0,b-c-x,a-c+y),min(a+b-c,a-x,b+y)+1):
        s+=(-1)**t*F(a+b-c)*F(a+b+c+1)//1/(F(t)*F(a+b-c-t)*F(a-x-t)*F(b+y-t)*F(c-b+x+t)*F(c-a-y+t))
    return (-1)**(a-b-z)*s/F(a+b-c)/F(a+b+c+1)*math.sqrt(f[a+b-c]*f[a-b+c]*f[b+c-a]/f[a+b+c+1]*f[a+x]*f[a-x]*f[b+y]*f[b-y]*f[c+z]*f[c-z])
@lru_cache(None)
def ck(k,l,m,l2,m2): # <l m|C^k_{m-m2}|l2 m2>
    return (-1)**m*math.sqrt((2*l+1)*(2*l2+1))*tj(l,k,l2,0,0,0)*tj(l,k,l2,-m,m-m2,m2)
# radial grid: panels with Gauss-Legendre, cumulative integration matrices
def grid(n,q=16):
    ed=np.concatenate([[0],np.geomspace(0.02,1,8),np.linspace(1,2.6*n*n+30*n,14*n+30)[1:]])
    x,w=np.polynomial.legendre.leggauss(q); V=np.polynomial.legendre.legvander(x,q-1); 
    I=np.zeros((q,q))                      # integral from -1 to x_i of Lagrange basis
    C=(V*w[:,None]).T*(np.arange(q)+.5)[:,None]
    for j in range(q):
        c=np.zeros(q);c[j]=1; ci=np.polynomial.legendre.legint(c,lbnd=-1); I[:,j]=np.polynomial.legendre.legval(x,ci)
    I=I@C; h=np.diff(ed)/2; r=(ed[:-1]+h)[:,None]+h[:,None]*x
    return r,h[:,None]*w,h,I,w
class R:
    def __init__(s,n):
        s.r,s.w,s.h,s.I,s.w0=grid(n); s.P={}; s.Yc={}
    def p(s,n,l):
        if (n,l) not in s.P:
            z=2*s.r/n; s.P[n,l]=np.exp(.5*(np.log(1/n**2)+gammaln(n-l)-gammaln(n+l+1))-z/2+(l+1)*np.log(z))*eval_genlaguerre(n-l-1,2*l+1,z)
        return s.P[n,l]
    def Y(s,a,b,k):
        if a>b:a,b=b,a
        if (a,b,k) not in s.Yc:
            d=s.p(*a)*s.p(*b); 
            g=d*s.r**k; cu=np.concatenate([[0],np.cumsum((g*s.w).sum(1))[:-1]])[:,None]+s.h[:,None]*(g@s.I.T)
            g=d/s.r**(k+1); t=(g*s.w).sum(1); up=np.concatenate([np.cumsum(t[::-1])[::-1][1:],[0]])[:,None]+t[:,None]-s.h[:,None]*(g@s.I.T)
            s.Yc[a,b,k]=(cu/s.r**(k+1)+up*s.r**k)
        return s.Yc[a,b,k]
    @lru_cache(None)
    def Rk(s,k,a,c,b,d):    # charge clouds ac and bd
        return float((s.Y(a,c,k)*s.p(*b)*s.p(*d)*s.w).sum())
def tei(X,a,b,c,d):         # <ab|cd>, orbitals (n,l,m)
    if a[2]+b[2]!=c[2]+d[2] or (a[1]+c[1]+b[1]+d[1])%2: return 0.0
    q=a[2]-c[2]; s=0.0
    for k in range(max(abs(a[1]-c[1]),abs(b[1]-d[1]),abs(q)),min(a[1]+c[1],b[1]+d[1])+1):
        if (k+a[1]+c[1])%2: continue
        s+=ck(k,a[1],a[2],c[1],c[2])*ck(k,d[1],d[2],b[1],b[2])*X.Rk(k,a[:2],c[:2],b[:2],d[:2])
    return s
def one(X,n):               # direct minus exchange with closed shells 1..n
    e=[]
    for l in range(n):
        s=0
        for n2 in range(1,n+1):
            for l2 in range(n2):
                s+=2*(2*l2+1)*X.Rk(0,(n,l),(n,l),(n2,l2),(n2,l2))
                s-=(2*l2+1)*sum(tj(l,k,l2,0,0,0)**2*X.Rk(k,(n,l),(n2,l2),(n,l),(n2,l2)) for k in range(abs(l-l2),l+l2+1,2))
        e.append(s)
    return e
def holes(X,n,k,twoMS,M,e): # k holes in shell n as k particles, minus one body
    orb=[(n,l,m,s) for l in range(n) for m in range(-l,l+1) for s in (1,-1)]
    st=[c for c in itertools.combinations(range(len(orb)),k) if sum(orb[i][3] for i in c)==twoMS and sum(orb[i][2] for i in c)==M]
    ix={c:i for i,c in enumerate(st)}; H=np.zeros((len(st),)*2)
    by={}
    for p,q in itertools.combinations(range(len(orb)),2): by.setdefault((orb[p][2]+orb[q][2],orb[p][3]+orb[q][3]),[]).append((p,q))
    memo={}
    def anti(p,q,u,v):
        if (p,q,u,v) not in memo:
            a,b,c,d=orb[p],orb[q],orb[u],orb[v]
            memo[p,q,u,v]=(tei(X,a[:3],b[:3],c[:3],d[:3]) if a[3]==c[3] and b[3]==d[3] else 0)-(tei(X,a[:3],b[:3],d[:3],c[:3]) if a[3]==d[3] and b[3]==c[3] else 0)
        return memo[p,q,u,v]
    for c,i in ix.items():
        H[i,i]-=sum(e[orb[a][1]] for a in c)
        for x,y in itertools.combinations(range(k),2):
            rest=[c[z] for z in range(k) if z not in (x,y)]; sg=(-1)**(x+y+1)
            for p,q in by[(orb[c[x]][2]+orb[c[y]][2],orb[c[x]][3]+orb[c[y]][3])]:
                if p in rest or q in rest: continue
                t=tuple(sorted(rest+[p,q])); j=ix[t]; xx,yy=t.index(p),t.index(q)
                H[j,i]+=sg*(-1)**(xx+yy+1)*anti(p,q,c[x],c[y])
    return np.linalg.eigvalsh(H),len(st),abs(H-H.T).max()
def electrons(X,n,M):       # ALL N electrons, two holes of the same spin, no particle-hole symmetry used
    sh=[(n,l,m) for l in range(n) for m in range(-l,l+1)]; core=[(a,l,m) for a in range(1,n) for l in range(a) for m in range(-l,l+1)]
    st=[c for c in itertools.combinations(range(len(sh)),2) if sh[c[0]][2]+sh[c[1]][2]==-M]
    al=core+sh; J=np.array([[tei(X,a,b,a,b) for b in al] for a in al]); K=np.array([[tei(X,a,b,b,a) for b in al] for a in al]); nc=len(core)
    H=np.zeros((len(st),)*2)
    for i,c in enumerate(st):
        u=np.ones(len(al)); u[[nc+c[0],nc+c[1]]]=0; o=np.ones(len(al)); t=u+o
        H[i,i]=.5*(t@J@t-u@K@u-o@K@o)
        for j in range(i):
            d=st[j]; com=set(c)&set(d)
            # occupied list of c (missing c0,c1) against d: c-det contains d-c, d-det contains c-d
            pc=sorted(set(d)-set(c)); pd=sorted(set(c)-set(d))
            occ=lambda h:[x for x in range(len(sh)) if x not in h]
            oc,od=occ(c),occ(d)
            sgn=(-1)**(sum(oc.index(x) for x in pc)+sum(od.index(x) for x in pd))
            if len(pc)==1:
                a,b=sh[pc[0]],sh[pd[0]]
                if a[2]!=b[2] or (a[1]+b[1])%2: continue
                v=sum(2*tei(X,a,z,b,z)-tei(X,a,z,z,b) for z in core)
                v+=sum(tei(X,a,z,b,z)*(1+(x in oc)) -(tei(X,a,z,z,b) if x in oc else 0) for x,z in enumerate(sh) if x!=pc[0]) + tei(X,a,a,b,a)
            else:
                a,b,g,h=sh[pc[0]],sh[pc[1]],sh[pd[0]],sh[pd[1]]; v=tei(X,a,b,g,h)-tei(X,a,b,h,g)
            H[i,j]=H[j,i]=sgn*v
    return np.linalg.eigvalsh(H),len(st)
def summary(X,n,k,ms,e,Mmax,top=4):
    ev={}; dim=0
    for M in range(Mmax,-1,-1):
        w,d,a=holes(X,n,k,ms,M,e); ev[M]=w; dim=max(dim,d); assert a<1e-10
    lev=[]; prev=[]
    for M in range(Mmax,-1,-1):       # peel off: new eigenvalues at M have L=M
        p=list(prev); 
        for x in ev[M]:
            j=next((i for i,y in enumerate(p) if abs(y-x)<2e-9),None)
            if j is None: lev.append((x,M))
            else: p.pop(j)
        prev=list(ev[M])
    lev.sort(); return lev[:top],dim
if __name__=="__main__":
    import resource
    n=int(sys.argv[1]); X=R(n); mode=sys.argv[2]; e=one(X,n)
    print("n",n,"norm err %.1e"%max(abs((X.p(a,l)**2*X.w).sum()-1) for a in range(1,n+1) for l in range(a)),"e_l",["%.6f"%x for x in e])
    if mode=="two":
        t,_=summary(X,n,2,2,e,2*n-3,60); s,_=summary(X,n,2,0,e,2*n-2,60); g=t[0][0]
        print("S=1 levels (dE,L):",[("%.4e"%(x-g),L) for x,L in t[:4]]," Hund L=%d first at %.6e"%(2*n-3,min(x for x,L in t if L==2*n-3)-g))
        print("M_S=0 levels      :",[("%.4e"%(x-g),L) for x,L in s[:7]])
        lt=t[0][1]
        for M in sorted({lt,min(lt+1,2*n-3),2*n-3}):
            w,d=electrons(X,n,M); print("all %d electrons, M_S=1, M_L=%d, %d determinants: lowest E_1 = %.10f"%(n*(n+1)*(2*n+1)//3-2,M,d,w[0]))
    if mode=="three":
        Lh=3*(n-1)-3
        t,d=summary(X,n,3,3,e,Lh+1,400); g=t[0][0]
        print("S=3/2:",[("%.4e"%(x-g),L) for x,L in t[:4]]," Hund L=%d first at %.6e"%(Lh,min([x for x,L in t if L==Lh]+[9e9])-g),"dim",d)
        for M in (0,1,t[0][1],t[0][1]+1): w,d,_=holes(X,n,3,1,M,e); print("M_S=1/2 M_L=%d dim %d lowest three:"%(M,d),["%.4e"%(x-g) for x in w[:3]])
    if mode=="order": print("increasing in l:",all(e[i]<e[i+1] for i in range(n-1)),"last step %.4e smallest step %.4e"%(e[-1]-e[-2],min(e[i+1]-e[i] for i in range(n-1))))
    print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss//2**20)
