# SECOND PROGRAM, two holes. Exact sums N,T,B,A of the trial states, the sign rule on the 40x40 torus, and an own check that the intervals
# in J leave no gap. Written separately from first/pair.cpp and first/cover.py; no common code. Reads only grid.txt (15 lower bounds, one hole).
# usage: pair.py main        8 to 10 moves, all intervals of the theorem (about 260 MB)
#        pair.py table 11    larger space, the numbers of Table 1 for small J (about 700 MB)
#        pair.py channels    lowest upper bounds in three sectors at equal size of the space (floating point, comparison only)
import os,sys,random,resource
from array import array
from fractions import Fraction as Fr
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20
# --- sign rule: ordinary Fock states on the torus, row-major order of the sites, state (-1)^(h1+h2) c_{h1}c_{h2}|full>
L=40; random.seed(5); XY=((1,0),(0,1),(-1,0),(0,-1)); cnt=0
def pos(p): return p[1]*L+p[0]
def eta(p,q): return (-1)**(sum(p)+sum(q)+pos(p)+pos(q)+(pos(q)<pos(p)))
for _ in range(200000):
    p=(random.randrange(L),random.randrange(L)); q=(random.randrange(L),random.randrange(L))
    if random.random()<.5: q=((p[0]+random.randint(-2,2))%L,(p[1]+random.randint(-2,2))%L)
    if p==q: continue
    k=random.choice(XY); y=((p[0]+k[0])%L,(p[1]+k[1])%L)
    if y==q: continue
    a,b=sorted((pos(p),pos(y))); between=b-a-1-(a<pos(q)<b)
    assert -(-1)**between*eta(p,q)*eta(y,q)==-1; cnt+=1
exch=all(eta((a,b),(c,d))==-eta((c,d),(a,b)) for a,b,c,d in ((1,2,3,4),(5,5,5,6),(0,39,0,0))); assert exch and cnt>190000
print('sign test on the 40-torus: hop amplitude -1 in all',cnt,'samples (wrap included); exchange of the two labels -1 by eta(q,p)=-eta(p,q):',exch)
S=40; C0=20*S+20
def enc(p): return C0+p[0]+S*p[1]
def shift(F,p): o=p[0]+S*p[1]; return F>>o if o>=0 else F<<-o
def bits(F):
    r=[]
    while F: l=F&-F; k=l.bit_length()-1; r.append((k%S-20,k//S-20)); F^=l
    return r
class Sp:
    def __init__(s,depth,K):
        s.K=K; s.id={}; s.L=[]; I=array('i');J=array('i');Z=array('b')
        for q in ((1,0),(0,1)): s.add(q,0)
        i=0
        for d in range(depth+1):
            end=len(s.L)
            while i<end:
                q,F=s.L[i]; h=((0,0),q)
                for a in (0,1):
                    for k in XY:
                        y=(h[a][0]+k[0],h[a][1]+k[1])
                        if y==h[1-a]: continue
                        m=1<<enc(y); G=F^m if F&m else F|(1<<enc(h[a]))
                        t=[h[0],h[1]]; t[a]=y; c,sg=s.nf(t[0],t[1],G)
                        n=s.id.get(c)
                        if n is None:
                            if d==depth: continue
                            n=s.add(*c)
                        I.append(i);J.append(n);Z.append(sg)
                i+=1
            if rss()>LIM: print('STOP memory'); sys.exit(1)
        n=len(s.L); s.n=n; s.I=np.array(I);s.J=np.array(J);s.Z=np.array(Z,dtype=np.int64)
        s.M=sp.csr_matrix((s.Z.astype(float),(s.I,s.J)),shape=(n,n)); assert abs(s.M-s.M.T).max()==0
        b=[];ad=[];mx=0
        for q,F in s.L:
            hs=(1<<C0)|(1<<enc(q)); t=0
            for o in (1,-1,S,-S): sh=F>>o if o>0 else F<<-o; t+=(sh&~F&~hs).bit_count()   # neighbours of flipped sites that are unflipped electrons
            b.append(t); ad.append(int(abs(q[0])+abs(q[1])==1)); mx=max([mx]+[max(abs(x),abs(y)) for x,y in bits(F)]+[max(map(abs,q))])
        s.b=np.array(b);s.a=np.array(ad);s.ext=mx
    def add(s,q,F): n=len(s.L); s.id[(q,F)]=n; s.L.append((q,F)); return n
    def nf(s,p,q,F):
        g=1
        if q<p: p,q=q,p; g=-1
        if (s.K[0]*p[0]+s.K[1]*p[1])&1: g=-g
        return ((q[0]-p[0],q[1]-p[1]),shift(F,p)),g
    def sym(s,f):
        im=np.empty(s.n,dtype=np.int64); sg=np.empty(s.n,dtype=np.int64)
        for i,(q,F) in enumerate(s.L):
            G=0
            for z in bits(F): G|=1<<enc(f(z))
            c,g=s.nf((0,0),f(q),G); im[i]=s.id[c]; sg[i]=g
        return im,sg
    def solve(s,J,g,chi):
        Dg=J*s.b/2+J*(1+g)/4*(8-s.a); A=sp.diags(Dg)-s.M; v=np.zeros(s.n); v[0]=1; v[1]=(-1 if chi=='d' else 0)
        w,x=sl.eigsh(A,k=1,which='SA',v0=v,tol=1e-9); x=x[:,0]; X=np.rint(x/abs(x).max()*2**19).astype(np.int64)
        def act(P,Y): r=np.zeros_like(Y); r[P[0]]=P[1]*Y; return r
        if chi=='d':
            X=X+act(s.m,X); R1=act(s.r,X); R2=act(s.r,R1); R3=act(s.r,R2); X=X-R1+R2-R3
            assert (act(s.r,X)==-X).all() and (act(s.m,X)==X).all() and X[0]==-X[1]!=0
        else:       # p_x: odd under x->-x, odd under inversion
            X=X-act(s.m,X); X=X-act(s.i,X); assert (act(s.m,X)==-X).all() and (act(s.i,X)==-X).all() and X[0]!=0==X[1]
        X=X.tolist(); N=sum(z*z for z in X); T=sum(int(q)*X[i]*X[j] for i,j,q in zip(s.I.tolist(),s.J.tolist(),s.Z.tolist()))
        return N,T,sum(int(b)*z*z for b,z in zip(s.b,X)),sum(int(a)*z*z for a,z in zip(s.a,X))
low={Fr(int(a),1000):Fr(int(b),10000)-2*Fr(int(a),1000) for a,b in (z.split(':') for z in open(os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))),'grid.txt')).read().split())}
grid=sorted(low); allok=True; covered={}
def job(s,K,chi,J,g):
    global allok
    N,T,B,A=s.solve(float(J),g,chi); u=lambda x:(-T+x*Fr(B,2)-x*(1+g)*Fr(A,4))/N
    k=grid.index(J); hi=grid[k+1] if k+1<len(grid) else None
    m=[2*low[J]-u(J)]+([2*low[hi]-u(hi)] if hi else [-(Fr(B,2)-(1+g)*Fr(A,4))/N])
    if hi or g>-1:
        allok&=min(m)>0
        if min(m)>0: covered.setdefault((chi,g),[]).append((J,hi))
    print('%s g=%2d J=%.3f states %d ext %d pair %.6f margin %.5f next/slope %.5f'%(chi,g,J,s.n,s.ext,float(u(J)+2*J*(1+g)),float(m[0]),float(m[1])),flush=True)
def mk(d,K):
    s=Sp(d,K)
    s.m=s.sym(lambda p:(-p[0],p[1]))
    if K==(1,1): s.r=s.sym(lambda p:(-p[1],p[0]))
    else: s.i=s.sym(lambda p:(-p[0],-p[1]))
    return s
mode=sys.argv[1]; LIM=900 if mode=='table' else 420
if mode=='main':
    s=mk(9,(0,0)); [job(s,(0,0),'p',J,1) for J in grid if J<=3]; del s
    s=mk(8,(1,1)); [job(s,(1,1),'d',J,g) for g in (1,0,-1) for J in grid if J>=Fr('0.4')]; del s
    s=mk(10,(1,1)); job(s,(1,1),'d',Fr('0.35'),1)
    inf=10**9
    def chain(iv,a,b):   # do the intervals cover [a,b] without a gap?
        x=a
        for lo,hi in sorted((lo,hi if hi else inf) for lo,hi in iv):
            if lo<=x<hi: x=hi
        return x>=b
    q=lambda z:Fr(z)
    tests=[('two holes bind, g=1, J>=0.3',covered[('p',1)]+covered[('d',1)],q('0.3'),inf),('d-wave state, g=1, J>=0.35',covered[('d',1)],q('0.35'),inf),
           ('d-wave state, g=0, J>=0.4',covered[('d',0)],q('0.4'),inf),('d-wave state, g=-1, 0.4<=J<=13',covered[('d',-1)],q('0.4'),q(13))]
    for name,iv,a,b in tests: c=chain(iv,a,b); allok&=c; print('no gap:',name,c)
    print('RESULT',allok); sys.exit(0 if allok else 2)
elif mode=='table':   # larger space, digits of the table at small J
    s=mk(int(sys.argv[2]),(0,0)); [job(s,(0,0),'p',J,1) for J in grid if J<=3]; del s
    s=mk(int(sys.argv[2]),(1,1)); [job(s,(1,1),'d',J,g) for g in (1,0,-1) for J in grid if Fr(35 if g==1 else 40,100)<=J<=3]
    print('RESULT',allok)
else:   # which channel is lowest at equal depth (upper bounds only)
    for K in ((0,0),(1,1),(1,0)):
        s=Sp(8,K)
        for J in (.4,1.,1.2,1.5,2.,4.):
            w=np.sort(sl.eigsh(sp.diags(J*s.b/2+J/2*(8-s.a))-s.M,k=3,which='SA',tol=1e-8)[0]); print('K',K,'J',J,'lowest three',np.round(w,5),flush=True)
    print('RESULT end')
