# Chain 1, upper bound for two holes (Section 6). Integers and rational numbers only: every inequality is decided exactly.
# The range [0,lam0] is cut into K pieces; no statement about convexity in lam of the whole bound is used.
# usage: pair.py check STATES.npz OUT [K]      reads the integer trial states, writes one line PAIR per interval of J
#        pair.py make  STATES.npz              computes new trial states (needs scipy; floating point, no part of the proof)
import sys, math
from array import array
from fractions import Fraction as Fr
import numpy as np
HOPS=8; KA=Fr(76,100); KB=Fr(78,100); PI=Fr(355,113)          # 355/113 > pi
GRID={1:(50,55),2:(52,55,60,65,70),5:(68,72,77,83,90,100,110,120),10:(115,120,130,145,165,190,220,270,340,440,600),13:(200,230,270,340,440,600)}   # 100 lam0 : 100 J
KIND={(1,50):'p',(2,52):'p',(2,55):'p',(2,60):'p',(2,65):'p',(5,68):'p',(5,72):'p',(5,77):'p',(5,83):'p'}                                      # all others: d
D4=[(1,0),(-1,0),(0,1),(0,-1)]
nb=lambda s:[(s[0]+a,s[1]+b) for a,b in D4]
def up(x,d=10**15): return Fr(-((-x.numerator*d)//x.denominator),d)       # smallest multiple of 1/d that is >= x
# ---------------- list of normal forms: holes (0,0) and q, q lexicographically positive, F = flipped sites; sign -1 if the holes change their order
def normal(ha,hb,F):
    sg=1
    if hb<ha: ha,hb,sg=hb,ha,-1
    return (hb[0]-ha[0],hb[1]-ha[1]),frozenset((x-ha[0],y-ha[1]) for x,y in F),ha,sg
def attached(q,F):                                                        # clusters of F that contain a neighbour of a hole
    seen=set(); todo=[s for h in((0,0),q) for s in nb(h) if s in F]
    while todo:
        s=todo.pop()
        if s in seen: continue
        seen.add(s); todo+=[t for t in nb(s) if t in F and t not in seen]
    return frozenset(seen)
def moves(q,F):
    for first in(True,False):
        h,o=((0,0),q) if first else (q,(0,0))
        for y in nb(h):
            if y==o: continue
            G=set(F)
            if y in F: G.discard(y)
            else: G.add(h)
            yield normal(y,o,G) if first else normal(o,y,G)
idx={}; order=[]; front=[((1,0),frozenset()),((0,1),frozenset())]
for l in range(HOPS+1):
    new=[]
    for c in front:
        if c in idx or len(attached(*c))!=len(c[1]): continue
        idx[c]=len(order); order.append(c)
        if l<HOPS: new+=[(m[0],m[1]) for m in moves(*c)]
    front=new
m=len(order); reg=[]; A=np.zeros(m,np.int64); B=np.zeros(m,np.int64); T=np.zeros(m,np.int64); hopE=array('q'); flE=array('q'); det=[]
def region(q,F): R={(0,0),q}|F; return R|{t for s in R for t in nb(s)}
bit=lambda s:s[0]+24+49*(s[1]+24)                                         # regions as bit masks on 49 x 49 sites; a shift by (a,b) is a shift by a+49b bits
ext=0
for q,F in order:
    R=region(q,F); ext=max(ext,max(max(abs(x),abs(y)) for x,y in R)); reg.append(sum(1<<bit(s) for s in R))
def outside(Rj,sh,Ri): k=sh[0]+49*sh[1]; return bin((Rj<<k if k>=0 else Rj>>-k)&~Ri).count('1')   # sites of the shifted region Rj outside Ri
for i,(q,F) in enumerate(order):
    hs={(0,0),q}; A[i]=int(q in nb((0,0))); B[i]=sum(t not in F and t not in hs for s in F for t in nb(s)); bonds={(min(s,t),max(s,t)) for s in region(q,F) for t in nb(s)}; T[i]=len(bonds)
    def put(q2,G,sh,sg,t):
        a=attached(q2,G); j=idx.get((q2,a))
        if j is None: return
        r=G-a
        if r:                                                             # a neutral set of flipped sites is left behind
            if sum((-1)**((x+y)%2) for x,y in r)==0:
                r=sorted(r); det.append((i,j,t,len(r)==2 and r[1] in nb(r[0])))
            return
        (flE if t else hopE).extend((i,j,sg,(sh[0]+sh[1])%2,outside(reg[j],sh,reg[i]),sh[0]**2+sh[1]**2))
    for q2,G,sh,sg in moves(q,F): put(q2,G,sh,sg,0)
    for y,z in bonds:
        if y in hs or z in hs or ((y in F)!=(z in F)): continue
        put(q,frozenset(F^{y,z}),(0,0),1,1)
nR=np.array([bin(R).count('1') for R in reg],np.int64); H=np.array(hopE,np.int64).reshape(-1,6); L=np.array(flE,np.int64).reshape(-1,6); mR=int(nR.max())
hs={(0,0),(1,0)}; R0=hs|{t for s in hs for t in nb(s)}; n0=len({(min(s,t),max(s,t)) for s in R0 for t in nb(s)}); assert (len(R0),n0)==(8,23)
print('normal forms',m,'hops',len(H),'flips',len(L),'detached',len(det),'largest region',mR,'all regions in [-%d,%d]^2'%(ext,ext),flush=True); assert ext<=10 and max(max(abs(q[0]),abs(q[1])) for q,F in order)<=9
mat=lambda E,s: (E[:,0],E[:,1],E[:,2]*(1-2*E[:,3]*(s=='d')))
def _mul(M,z): o=np.zeros(m,np.int64); np.add.at(o,M[0],M[2]*z[M[1]]); return o
for E in(H,L):
    for s in 'pd':
        i,j,v=mat(E,s); a,b=(np.sort((x*m+y)*4+v) for x,y in((i,j),(j,i))); assert (a==b).all()     # symmetric, jump by jump
# ---------------- constants of the vacuum, rational upper bounds that satisfy the inequalities (4.3), (6.2) exactly
def expup(x):
    assert 0<=x<=1; s=t=Fr(1)
    for i in range(1,25): t=t*x/i; s+=t
    return up(s+2*t*x/25)
def vac(lam,k):
    C=max(Fr(2,s)*(Fr(4-s,2)*(k**(6-4*s)+k**6)+2*c*k**6) for s,c in((1,0),(2,1),(3,2),(4,4))); Cd=(2*k**2+14*k**4+8*k**6)/6
    f,c,cd=float(lam),float(C),float(Cd); et=r=0.
    for _ in range(4000): x=.87*f*r; et,r=f*(cd*(1+x)+c*r),f*math.exp(et)*(cd*(1+x)+c*r)
    et=up(Fr(et)*(1+Fr(1,10**8))); r=up(Fr(r)*(1+Fr(1,10**8))); E=expup(et); w=Cd*(1+Fr(87,100)*lam*r)+C*r
    assert lam*w<=et and lam*E*w<=r                                       # (4.3)
    return C,r,E
def qp(lam):
    C,r,E=vac(lam,KA); g1=lam/6*(1+Fr(87,100)*lam*r); d=1-lam*C*E; assert d>0; k=KA
    c1=lam*E/d*max(4/(8*k**8),3/(10*k**10),2/(12*k**12)); c2=E*(2*k**8+14*k**10+8*k**12); U=lam/6/(1-lam/6*c1*c2); assert U>0; U=up(U); a=up(c1*U)
    U=up(lam/6*(1+a*c2)*(1+Fr(1,10**9))); a=up(c1*U); assert 6*U>=lam*(1+a*c2) and a>=c1*U     # (6.2)
    q=up(g1+E*lam*C*r*(U+a*k**6)); p=up(4*g1*U+Fr(89,100)*a*2*lam*KB**6*vac(lam,KB)[1]); s=Fr(math.isqrt(p.numerator*10**30//p.denominator)+1,10**15); assert s*s>=p
    return q,p,s
assert all(Fr(b,16)*(KA/KB)**b<=Fr(89,100) for b in range(8,60)) and Fr(61,60)*KA/KB<1
def dot(v,w):                                                             # exact sum of v*w, v>=0 below 2^62, 0<=w<2^28, at most 2^17 terms
    assert v.min()>=0 and w.min()>=0 and w.max()<2**28 and len(v)<2**17; M=(1<<16)-1
    return sum(int((((v>>s)&M)*w).sum())<<s for s in(0,16,32,48))
# ---------------- the bound (6.4) for one state at J=j/100, all lam in [0,l/100]
def bound(z,kind,l,j,K,con):
    Mh=mat(H,kind); Mf=mat(L,kind); N=int((z*z).sum()); assert N<2**52; hz=_mul(Mh,z); fz=_mul(Mf,z); az=np.abs(z)
    S=lambda v:int(v.sum()); zz=lambda E:np.abs(z[E[:,0]]*z[E[:,1]])
    sT=S(z*hz); sV=S(z*fz); dg=8-A+B; sD=S(z*z*dg); nt=Fr(S(z*z*T),N); P1=Fr(S(zz(H)*H[:,4]),N); P2=Fr(S(zz(L)*L[:,4]),N); Kh=Fr(S(zz(H)*H[:,5]),N)
    de=[[0,0],[0,0]]
    for a,b,t,dm in det: de[t][dm]+=abs(int(z[a])*int(z[b]))
    J=Fr(j,100); D=20000*K; Es=[]; rs=[]
    for k in range(K+1):                                                  # all energies in units 1/D;  J/2 = 100 j K/D, lam J/2 = l k j/D
        num=-sT*D+100*j*K*sD+l*k*j*sV; E=-((-num)//N); Es.append(Fr(E,D))   # E/D >= E_X
        v=(100*j*K*dg-E)*z-D*hz+l*k*j*fz; rs.append(Fr(dot(np.abs(v),nR*az),N*D))
    env=Fr(1,2)*(PI/101)**2*Kh; best=None
    for k,(q,p,s) in enumerate(con):
        h=Fr(l*(k+1)*j,D); err=(nt*h*q+p*(max(rs[k],rs[k+1])+P1+h*P2)+2*(Fr(de[0][1],N)*q+Fr(de[0][0],N)*s)+2*h*(Fr(de[1][1],N)*q+Fr(de[1][0],N)*s)+env)/(1-mR*p)
        w=max(Es[k],Es[k+1])+err; best=w if best is None else max(best,w)
    return up(best,10**7)
def state(l,j):
    import scipy.sparse as sp, scipy.sparse.linalg as sl
    kind=KIND.get((l,j),'d'); J=j/100; q=float(qp(Fr(l,100))[0]); f=lambda M: sp.csr_matrix((M[2].astype(float),(M[0],M[1])),shape=(m,m))
    M=sp.diags(J/2*(8-A+B)+T*l*J/200*q)-f(mat(H,kind))+l*J/200*f(mat(L,kind)); g=np.random.default_rng(7)
    x=sl.eigsh(M,k=1,which='SA',tol=1e-11,v0=np.exp(-.5*B)*(1+.3*g.normal(size=m)))[1][:,0]
    return np.rint(x/abs(x).max()*2**22).astype(np.int32)
if sys.argv[1]=='make':
    np.savez_compressed(sys.argv[2],**{'l%d_j%d'%(l,j):state(l,j) for l in GRID for j in GRID[l][:-1]}); print('RESULT states written')
else:
    Z=np.load(sys.argv[2]); K=int(sys.argv[4]) if len(sys.argv)>4 else 80; out=open(sys.argv[3],'w')
    for l,Js in GRID.items():
        con=[qp(Fr(l*(k+1),100*K)) for k in range(K)]
        for a,b in zip(Js,Js[1:]):
            kind=KIND.get((l,a),'d'); z=Z['l%d_j%d'%(l,a)].astype(np.int64); assert len(z)==m and 0<abs(z).max()<=2**22
            ua,ub=(bound(z,kind,l,j,K,con) for j in(a,b)); s='PAIR lam0 %.2f J %.2f %.2f kind %s upper %.7f %.7f'%(l/100,a/100,b/100,kind,ua,ub); print(s,flush=True); print(s,file=out)
        q,p,s=con[-1]; c=up(Fr(7,2)+n0*Fr(l,200)*q/(1-8*p),10**7); s='REST lam0 %.2f two holes at rest, upper/J %.7f  (q %.6f p %.6f)'%(l/100,c,q,p); print(s,flush=True); print(s,file=out)
    out.close(); print('RESULT %d intervals, K=%d, exact arithmetic'%(sum(len(v)-1 for v in GRID.values()),K))
