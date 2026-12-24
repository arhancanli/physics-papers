# PROGRAM C: verifies functions written by program B:  E(3)-E(0) >= c  in the t-J_z model, t = 1, L >= 64.  Python integers and numpy int64; own lists; no code in common with programs A and B.
# phi(c) = u(c) for c in the finite table T (up to translations and the 8 symmetries), else g[a][min(b,60)]. Required for EVERY configuration c of three holes:
#        sum over hops phi(c') <= w(c) phi(c),      w = J b/2 + J(1+g)(12-a)/4 - c.
# Rows with g only: the change of b in a hop depends on the spins at distance <= 2 from the moving hole. So a row sum is a sum over the holes, and it couples them only through the sites that
# are near two holes. For every pattern on these shared sites the best pattern on the private sites of each hole is taken, with a budget for the broken bonds.
# usage: check_c.py FILE... [claim=NUMBER] [drop=NUMBER] [selftest]      exit status 0: all verified, 2: not all
import sys,itertools,resource,numpy as np
from fractions import Fraction as Q
NB=((0,1),(1,0),(0,-1),(-1,0));BM=60
add=lambda p,q:(p[0]+q[0],p[1]+q[1]);dist=lambda p,q:abs(p[0]-q[0])+abs(p[1]-q[1])
SY=[(1,0,0,1),(0,-1,1,0),(-1,0,0,-1),(0,1,-1,0),(-1,0,0,1),(0,1,1,0),(1,0,0,-1),(0,-1,-1,0)]
def norm(H,F):
    best=None
    for m in SY:
        t=lambda p:(m[0]*p[0]+m[1]*p[1],m[2]*p[0]+m[3]*p[1]);h=sorted(map(t,H));o=h[0];k=(tuple((x-o[0],y-o[1]) for x,y in h),tuple(sorted((x-o[0],y-o[1]) for x,y in map(t,F))))
        if best is None or k<best:best=k
    return best
def ab(H,F):
    F=set(F);return sum(dist(p,q)==1 for p,q in itertools.combinations(H,2)),sum(1 for f in F for d in NB if add(f,d) not in F and add(f,d) not in H)
def nbrs(H,F):
    F=frozenset(F)
    for i,h in enumerate(H):
        for d in NB:
            y=add(h,d)
            if y in H:continue
            yield H[:i]+(y,)+H[i+1:],(F-{y} if y in F else F|{h})
ball=lambda h,hs:sorted({add(h,(x,y)) for x in range(-2,3) for y in range(-2,3) if abs(x)+abs(y)<=2}-set(hs))
class Shape:                                                       # all patterns of the electrons near the holes hs; the row is g[a+da][b+D] summed over all hops
    def __init__(s,hs):
        s.hs=hs=tuple(hs);B=[ball(h,hs) for h in hs];cnt={}
        for z in B:
            for p in z:cnt[p]=cnt.get(p,0)+1
        s.sh=[p for p in sorted(cnt) if cnt[p]>1];ns=len(s.sh);q=np.arange(1<<max(ns-1,0),dtype=np.int32);bit=lambda p:(q>>s.sh.index(p))&1  # the last shared site has value 0 (flip of all values)
        s.bs=np.zeros(len(q),dtype=np.int16);n=0
        for i,p in enumerate(s.sh):
            for r in s.sh[i+1:]:
                if dist(p,r)==1 and any(dist(p,h)==1 or dist(r,h)==1 for h in hs):s.bs+=(bit(p)^bit(r)).astype(np.int16);n+=1
        s.part=[]
        for h,z in zip(hs,B):
            S=[p for p in z if cnt[p]>1];Z=S+[p for p in z if cnt[p]==1];v=np.arange(1<<len(Z),dtype=np.int32);V={p:((v>>i)&1).astype(np.int8) for i,p in enumerate(Z)}
            bl=np.zeros(len(v),dtype=np.int16);nb=0
            for i,p in enumerate(Z):
                for r in Z[i+1:]:
                    if dist(p,r)==1 and (cnt[p]==1 or cnt[r]==1) and (dist(p,h)==1 or dist(r,h)==1):bl+=V[p]^V[r];nb+=1
            hop=[]
            for d in NB:
                y=add(h,d)
                if y in hs:continue
                D=np.zeros(len(v),dtype=np.int16)
                for e in NB:
                    r=add(h,e)
                    if r!=y and r not in hs:D+=1-(V[r]^V[y])       # the electron arrives at h with the value 1-d_y
                    r=add(y,e)
                    if r!=h and r not in hs:D-=V[r]^V[y]
                hop.append((sum(dist(y,o)==1 for o in hs if o!=h)-sum(dist(h,o)==1 for o in hs if o!=h),D))
            six=np.zeros(len(q),dtype=np.int64)
            for i,p in enumerate(S):six+=bit(p).astype(np.int64)<<i
            key=(v&((1<<len(S))-1)).astype(np.int64)*(nb+1)+bl;o=np.argsort(key,kind='stable');k=key[o];st=np.flatnonzero(np.r_[True,k[1:]!=k[:-1]])
            s.part.append((nb,o,st,k[st],1<<len(S),six,hop))
        s.n=n+sum(p[0] for p in s.part);s.patterns=0
    def tables(s,g,a,b):                                           # M[i][shared pattern][budget] = largest partial row of hole i with at most so many broken bonds
        r=[]
        for nb,o,st,k,m,six,hop in s.part:
            t=0
            for da,D in hop:t=t+g[a+da][np.clip(b+D,0,BM)]
            M=np.full(m*(nb+1),-1,dtype=np.int64);M[k]=np.maximum.reduceat(t[o],st);r.append((nb,np.maximum.accumulate(M.reshape(m,nb+1),axis=1),six))
        return r
    def top(s,g,a,b,exact=False):                                  # upper bound for all rows with b broken bonds in all (three holes); exact: the maximum over the local patterns with at most b broken bonds
        T=s.tables(g,a,b);R=b-s.bs.astype(np.int64);ok=R>=0
        if not exact:return int(sum(np.where(ok,M[six,np.clip(R,0,nb)],0) for nb,M,six in T)[ok].max())
        best=0;(n0,M0,i0),(n1,M1,i1),(n2,M2,i2)=T
        for x in range(n0+1):
            for y in range(n1+1):
                z=R-x-y;k=z>=0
                if k.any():
                    u,v,w=M0[i0[k],x],M1[i1[k],y],M2[i2[k],np.minimum(z[k],n2)];j=(u>=0)&(v>=0)&(w>=0)
                    if j.any():best=max(best,int((u+v+w)[j].max()))
        return best
    def budget(s,g,a,b):                                           # m[z] = largest row with at most z broken bonds next to the hole(s), z = 0..b (one or two holes)
        T=s.tables(g,a,b);m=np.full(max(b,s.n)+1,-1,dtype=np.int64)
        if len(T)==1:m[:T[0][0]+1]=T[0][1][0]
        else:
            (n0,M0,i0),(n1,M1,i1)=T
            for x in range(n0+1):
                for y in range(n1+1):
                    u,v=M0[i0,x],M1[i1,y];j=(u>=0)&(v>=0);np.maximum.at(m,s.bs[j].astype(np.int64)+x+y,(u+v)[j])
        return np.maximum.accumulate(m)[:b+1]
def brute(hs,g,a,b):                                               # test only: all patterns of all sites together
    Z=sorted(set().union(*(ball(h,hs) for h in hs)));best=0;nn=[(i,j) for i,p in enumerate(Z) for j,r in enumerate(Z[:i]) if dist(p,r)==1 and any(dist(p,h)==1 or dist(r,h)==1 for h in hs)]
    for lo in range(0,1<<(len(Z)-1),1<<16):
        v=np.arange(lo,min(lo+(1<<16),1<<(len(Z)-1)),dtype=np.int32);V={p:((v>>i)&1).astype(np.int8) for i,p in enumerate(Z)};bl=sum((V[Z[i]]^V[Z[j]]).astype(np.int16) for i,j in nn);t=0
        for i,h in enumerate(hs):
            for d in NB:
                y=add(h,d)
                if y in hs:continue
                D=sum((1-(V[r]^V[y])).astype(np.int16) for r in (add(h,e) for e in NB) if r!=y and r not in hs)-sum((V[r]^V[y]).astype(np.int16) for r in (add(y,e) for e in NB) if r!=h and r not in hs)
                da=sum(dist(y,o)==1 for o in hs if o!=h)-sum(dist(h,o)==1 for o in hs if o!=h);t=t+g[a+da][np.clip(b+D,0,BM)]
        k=bl<=b
        if k.any():best=max(best,int(t[k].max()))
    return best
class Claim:
    def __init__(s,fn,claim,drop):
        L=open(fn).read().split('\n');h=L[0].split();s.J=Q(int(h[1]),1000);s.gg=int(h[3]);s.c=claim if claim is not None else Q(int(h[5]),10000);s.Be=int(h[7]);s.g=[list(map(int,l.split()[2:])) for l in L[1:4]]
        s.K=s.J*(1+s.gg);s.U={};s.bad=dict.fromkeys(('form','table','next','near','linked','unlinked','high'),0);s.near=[0,0]
        for l in L[4:]:
            if not l.strip():continue
            p,q=l.split(';');p=p.split();k=norm([tuple(map(int,z.split(','))) for z in p[1:]],[tuple(map(int,z.split(','))) for z in q.split()]);s.bad['form']+=k in s.U or int(p[0])<=0;s.U[k]=int(p[0])
        s.bad['form']+=sum(len(r)!=BM+1 for r in s.g)+sum(z<=0 for r in s.g for z in r)+sum(x<y for r in s.g for x,y in zip(r,r[1:]))+(max(map(max,s.g))>=1<<58)+(max(s.U.values())>=1<<58)
        if drop is not None:del s.U[sorted(s.U)[drop]]
        s.G=[np.array(r,dtype=np.int64) for r in s.g]
    def w(s,a,b):return s.J*b/2+s.K*(12-a)/4-s.c
    def ge(s,a,b):return s.g[a][min(b,BM)]
    def phi(s,H,F):
        k=norm(H,F);return s.U[k] if k in s.U else s.ge(*ab(H,F))
    def finite(s):
        out=set()
        for (H,F),u in s.U.items():
            t=0
            for z in nbrs(H,F):
                k=norm(*z);t+=s.phi(*z)
                if k not in s.U:out.add(k)
            s.bad['table']+=t>s.w(*ab(H,F))*u
        for H,F in out:s.bad['next']+=sum(s.phi(*z) for z in nbrs(H,F))>s.w(*ab(H,F))*s.ge(*ab(H,F))
        s.out=len(out)
    def row(s,hs,F,a,b,ch,Be):
        s.near[0]+=1
        if sum(s.ge(x,y) for x,y in ch)>s.w(a,b)*s.ge(a,b):s.near[1]+=1;s.bad['near']+=norm(hs,F) not in s.U
        for e in range(4,Be-b+1):s.bad['near']+=sum(s.ge(x,y+e) for x,y in ch)>s.w(a,b+e)*s.ge(a,b+e)
def geometry():
    ds=[(x,y) for x in range(-3,4) for y in range(-3,4) if 0<abs(x)+abs(y)<=3];return sorted({norm(((0,0),p,q),())[0] for p in ds for q in ds if p!=q})
def nearsets(geo,Be,cl):                                           # linked holes: recursion over undecided sites
    sys.setrecursionlimit(10000)
    for hs in geo:
        HS=set(hs);start=sorted({add(h,(x,y)) for h in hs for x in range(-2,3) for y in range(-2,3) if abs(x)+abs(y)<=2}-HS)
        def rec(todo,F,Z,b):
            if b>Be:return
            if F and not todo or len(F)>6:                         # every occupied row and column has two border bonds; those to a hole do not count
                r=len({x for x,_ in F})+len({y for _,y in F})
                if 2*r-sum(add(f,d) in HS for f in F for d in NB)-sum(add(f,d) in HS for f in todo for d in NB)>Be:return
            if not todo:
                a,b0=ab(hs,F);assert b0==b;ch=[ab(*z) for z in nbrs(hs,F)]
                for c in cl:c.row(hs,F,a,b,ch,Be)
                return
            s=todo[0];n=[add(s,d) for d in NB if add(s,d) not in HS]
            rec(todo[1:],F,Z|{s},b+sum(z in F for z in n));rec(todo[1:]+[z for z in n if z not in F and z not in Z and z not in todo],F|{s},Z,b+sum(z in Z for z in n))
        rec(start,frozenset(),frozenset(),0)
def main(files,claim,drop,selftest):
    cl=[Claim(f,claim,drop) for f in files];geo=geometry();SH=[(ab(hs,())[0],Shape(hs)) for hs in geo];one=Shape(((0,0),));PR=[(dist(q,(0,0)),Shape(((0,0),q))) for q in ((0,1),(1,1),(0,2),(1,2),(0,3))]
    if selftest:                                                   # the maximum over all patterns together, on shapes with few sites
        k=n=0;g=cl[0].G
        for a,s in SH:
            if len(set().union(*(ball(h,s.hs) for h in s.hs)))<=20:
                for b in (0,3,5,7,9,12,20,45):n+=1;x=brute(s.hs,g,a,b);k+=s.top(g,a,b,True)!=x or s.top(g,a,b)<x
        for d,s in PR[:3]:
            for b in (0,2,4,7,30):
                m=s.budget(g,int(d==1),b);n+=1;k+=int(m[b])!=brute(s.hs,g,int(d==1),b)
        print('SELFTEST %d comparisons with all patterns together, different %d'%(n,k),flush=True);cl[0].bad['form']+=k
    for Be in sorted({c.Be for c in cl}):nearsets(geo,Be,[c for c in cl if c.Be==Be])
    ok=True
    for c in cl:
        c.finite();ex=0
        for a,s in SH:
            for b in range(c.Be+1,BM+1):
                r=c.w(a,b)*c.ge(a,b)
                if s.top(c.G,a,b)>r:ex+=1;c.bad['linked']+=s.top(c.G,a,b,True)>r
        for b in range(BM+1):
            for a in (0,1):
                r=c.w(a,b)*c.ge(a,b);m=one.budget(c.G,a,b)
                if a==0:c.bad['unlinked']+=any(int(m[i])+int(m[j])+int(m[b-i-j])>r for i in range(b+1) for j in range(i,b+1-i))
                for d,s in PR:
                    if (d==1)==(a==1):x=s.budget(c.G,a,b);c.bad['unlinked']+=int(np.where(x>=0,x+m[::-1],-1).max())>r
        c.bad['high']=sum(12*max(r[BM-3] for r in c.g)>c.w(a,BM+1)*c.g[a][BM] for a in range(3));good=not any(c.bad.values());ok&=good
        print('CHECK J %s g %d: E3-E0 >= %s  T %d, next to T %d, near sets %d (violating the g-row, in T: %d), linked shapes %d (rows with exact budget %d); failed %s  %s'%(float(c.J),c.gg,float(c.c),len(c.U),c.out,c.near[0],c.near[1],len(geo),ex,{k:int(v) for k,v in c.bad.items() if v},'PROVED' if good else 'NOT PROVED'),flush=True)
    print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024)));print('RESULT',ok);return ok
if __name__=='__main__':
    A=sys.argv[1:];get=lambda k:next((z.split('=')[1] for z in A if z.startswith(k+'=')),None);f=[z for z in A if '=' not in z and z!='selftest'];c=get('claim');d=get('drop')
    sys.exit(0 if main(f,Q(c) if c else None,int(d) if d else None,'selftest' in A) else 2)
