# Tests of the three short proofs of Section 9 (b) and of the raise 3 -> 4 on random lattice paths; written from the text only. Every control drops one hypothesis and must find a violation.
import random,sys,resource
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
u=lambda d:U[d%6]
add=lambda p,q:(p[0]+q[0],p[1]+q[1]); sub=lambda p,q:(p[0]-q[0],p[1]-q[1])
def mb(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def dist(a,b):
    x,y=b[0]-a[0],b[1]-a[1]; return max(abs(x),abs(y),abs(x+y))
def ends(P,Ds):   # ends of older lines of a path with nodes P and counted directions Ds (Ds[i]: P[i]->P[i+1]): at every corner the older ray goes on by one edge
    return [(i,add(P[i],u(Ds[i-1])),Ds[i]-Ds[i-1]) for i in range(1,len(Ds)) if Ds[i]!=Ds[i-1]]
# ---- test 1: the new plan at a raise (g=0). x=(0,0); the old plan runs on from x in the direction 0 for ever.
def grow_back(rng,first,lo,n,ray,far,tail):
    # path backwards from x; first: direction of the last edge; lo(p): smallest direction allowed at an edge that leaves p; ray: forbid the old last ray; tail: length of the straight ray of Gamma behind x
    d=first; P=[(0,0)]; Ds=[]; occ={(0,0)}; run=1; tgt=(rng.choice((0,0,-1,-1,-2)),rng.randint(1,9))
    while len(Ds)<n:
        p=sub(P[-1],u(d))
        if p in occ or (ray and p[1]==0 and p[0]>0) or d<lo(p): break
        P.append(p); Ds.append(d); occ.add(p)
        c=[]
        for t in (-1,0,1,2):       # turn at p from the older edge e to d: d-e=t
            e=d-t
            q=sub(p,u(e))
            if t==-1 and run<2 and len(Ds)>1 and Ds and nxt==-1: continue   # two right corners are two edges apart
            if q in occ or (ray and q[1]==0 and q[0]>0) or e<lo(q): continue
            c.append((dist(q,tgt)+rng.random()*3,t,e))
        if not c: break
        c.sort(); _,t,e=c[0] if rng.random()<.75 else rng.choice(c)
        if t!=0: nxt=t; run=1
        else: run+=1
        d=e
    return P[::-1],Ds[::-1]
def test1(rng,N,case,low=0,ray=True,H=99):
    bad=near=0; ex=None
    first={1:1,2:0,3:1,4:0}[case]    # 1: x=Z, reached in direction g+1, new ray straight on; 2: inside the last ray; 3: way out; 4: control of the way out, x reached in direction g
    for _ in range(N):
        lo=lambda p:low if (p[0]>-H and p[0]+p[1]>-H) else -6
        P,Ds=grow_back(rng,first,lo,rng.randint(4,46),ray,None,0)
        if len(Ds)<3: continue
        G=set(P); E=ends(P,Ds); T=[t for _,t,_ in E]
        if any(t in G or (t[1]==0 and t[0]>0) for t in T) or len(set(T))<len(T): continue     # ends of older lines: different, not on Gamma
        if case in(1,2): new=[(0,j) for j in range(1,60)]; tip=None
        else: new=[(-1,1+j) for j in range(0,60)]; tip=(-2,2)
        if case==3: T=T+[(0,1)]                # the tip of the corner Z itself
        near+=any((0,j) in G or (-1,j) in G or (-2,j) in G or (1,j) in G for j in range(1,40))
        v=[q for q in new if q in G]+[q for q in new if q in T]+([tip] if tip and (tip in G or tip in T) else [])
        if v: bad+=1; ex=ex or (v[0],P,Ds)
    return N,near,bad,ex
def escapes(occ,front,box=40):   # the plan goes on from the front to the far left inside x<0
    seen={front}; st=[front]
    while st:
        p=st.pop()
        if p[0]<=-box: return True
        for d in range(6):
            q=add(p,u(d))
            if q[0]<0 and abs(q[1])<=2*box and q not in occ and q not in seen: seen.add(q); st.append(q)
    return False
# ---- test 2: no end of an older line on h above a; test 2b: where tips lie below a
def test2(rng,N,low=2,cross=False):
    bad=tipbelow=used=left=0; ex=exb=None
    for _ in range(N):
        d0=rng.choice((2,3)); din=d0-rng.choice((-1,0,1)); P=[(0,0)]; Ds=[]
        if din<low: din=d0
        occ={(0,0)}; d=d0; last=d0-din; run=1; tg=(rng.choice((-1,0,1)) ,rng.randint(1,8)) if rng.random()<.7 else (0,-rng.randint(1,6))
        for _ in range(rng.randint(2,60)):
            q=add(P[-1],u(d))
            if q in occ or (q[0]>=0 and not cross) or (q[0]==0 and q[1]>0): break
            P.append(q); Ds.append(d); occ.add(q); c=[]
            for t in (-1,0,1,2):
                if d+t<low or (t==-1 and last==-1 and run<2): continue
                z=add(q,u(d+t))
                if z in occ or (z[0]>=0 and not cross) or (z[0]==0 and z[1]>0): continue
                c.append((dist(z,tg)+3*rng.random(),t))
            if not c: break
            c.sort(); t=c[0][1] if rng.random()<.75 else rng.choice(c)[1]
            if t: last=t; run=1
            else: run+=1
            d+=t
        if not Ds: continue
        used+=1; E=ends(P,Ds)+([(0,u(din),d0-din)] if din!=d0 else [])
        if any(t in occ for _,t,_ in E): continue
        if any(t[0]==0 and t[1]>0 for _,t,_ in E): bad+=1; ex=ex or (P,[din]+Ds)
        b=[x for x in E if x[1][0]==0 and x[1][1]<0]
        if b and escapes(occ,P[-1]):
            left+=any(x[2]>0 for x in b); tipbelow+=any(x[2]<0 for x in b)
            if any(x[2]<0 for x in b): exb=min(exb or (P,[din]+Ds),(P,[din]+Ds),key=lambda z:len(z[0]))
    return used,bad,ex,tipbelow,exb,left
# ---- test 4: at the raise 3 -> 4 the last node on x=0 is the lowest one (a=(0,0), the chain goes on to the left for ever)
def test4(rng,N,low=2,strip=True):
    bad=boards=more=0; ex=None
    for _ in range(N):
        d0=rng.choice((2,3)); ray=(lambda p:p[0]<0 and ((d0==3 and p[1]==0) or (d0==2 and p[1]==-p[0])))
        d=d0-rng.choice((-1,0,1)); P=[(0,0)]; occ={(0,0)}; mx=0; run=1; nxt=d0-d; tg=(rng.randint(-2,2),rng.randint(-8,8)); Ds=[]
        for k in range(rng.randint(6,70)):
            p=sub(P[-1],u(d)); q0=P[-1]
            if p in occ or ray(p) or (min(p[0],q0[0])<=0 and d<low): break
            P.append(p); Ds.append(d); occ.add(p); mx=max(mx,p[0]); 
            if (p[0]==mx and (not strip or True)) or not strip:
                boards+=1; col=[z for z in P[1:] if z[0]==0]; more+=bool(col)
                if any(z[1]<0 for z in col): bad+=1; ex=ex or (P[::-1],Ds[::-1]); break
            c=[]
            for t in (-1,0,1,2):
                e=d-t; z=sub(p,u(e))
                if t==-1 and nxt==-1 and run<2: continue
                if z in occ or ray(z) or (min(z[0],p[0])<=0 and e<low): continue
                c.append((dist(z,tg)+3*rng.random(),t))
            if not c: break
            c.sort(); t=c[0][1] if rng.random()<.7 else rng.choice(c)[1]
            if t: nxt=t; run=1
            else: run+=1
            d-=t
            if dist(p,tg)<2: tg=(rng.randint(0,12),rng.randint(-12,12))
    return boards,more,bad,ex
# ---- test 3: g=0. A=(0,0), target line x=R, end of the plan (R,m). Every node p with |edges behind p| <= budget = R-Delta/2+C3 lies in front of A and >= 6 columns to the right of K' (K' below A: at most D columns to the right of A at depth D; above A: x<=0)
def test3(mlow,C3=40,R=900):
    worst=10**9; bad=0
    for Delta in (100,140,200,400):
        B=R-Delta/2+C3
        for X in range(-60,R):
            for D in range(-300,700):
                k=max(D,0) if D>0 else 0
                if X-k>=6: continue
                # nearest end (R,m), m>=mlow
                vx=R-X; best=None
                y0=-D; m=min(max(y0,mlow),10**6)      # vertical distance zero or the smallest m: |v| = max(|a|,|b|,|a+b|) is smallest for b in [-a,0]
                lo_=y0-vx; m=mlow if mlow>y0 else max(mlow,lo_)
                v=dist((X,y0),(R,m)); worst=min(worst,v-B); bad+=v<=B
    return bad,worst
if __name__=='__main__':
    rng=random.Random(20270101); q=int(sys.argv[1]) if len(sys.argv)>1 else 40000
    for c,n in ((1,'straight on at Z'),(2,'from inside the last ray'),(3,'way out')):
        for H in (99,4)+((3,) if c==3 else ()): r=test1(rng,q,c,H=H); print('RESULT raise, case' if H>3 else 'CONTROL raise, region too small (violations must be > 0), case',n,'| directions >= g at nodes less than',H,'steps behind | boards',r[0],'near the new ray',r[1],'violations',r[2],r[3] if r[3] else '',flush=True)
    for a,k in (('directions >= g dropped',dict(case=1,low=-6)),('directions >= g dropped, way out',dict(case=3,low=-6)),('old last ray may be crossed',dict(case=1,ray=False)),('way out, Z reached in direction g',dict(case=4))):
        r=test1(rng,q,**k); print('CONTROL raise,',a,'| violations',r[2],'(must be > 0)',r[3][0] if r[3] else '',r[3][2][-14:] if r[3] else '',flush=True)
    r=test2(rng,3*q); print('RESULT ends on h above a | boards',r[0],'violations',r[1],r[2] or '','| boards from which the plan can go on to the left: end of a LEFT corner on x=0 below a',r[5],'(claimed 0), TIP of a right corner there',r[3],'(the old sentence said 0), directions',r[4][1] if r[4] else '',flush=True)
    r=test2(rng,3*q,low=-6); print('CONTROL ends on h, directions >= 2 dropped | violations',r[1],'(must be > 0)',r[2][1] if r[2] else '',flush=True)
    r=test2(rng,3*q,cross=True); print('CONTROL ends on h, a not the last node on x=0 | violations',r[1],'(must be > 0)',r[2][1] if r[2] else '',flush=True)
    r=test4(rng,3*q); print('RESULT raise 3 to 4, last node is the lowest | boards',r[0],'with other nodes on x=0',r[1],'violations',r[2],r[3] or '',flush=True)
    r=test4(rng,3*q,low=-6); print('CONTROL raise 3 to 4, directions >= 2 dropped | violations',r[2],'(must be > 0)',r[3][1] if r[3] else '',flush=True)
    r=test3(0); print('RESULT g=0, six columns and nothing behind A | bad nodes',r[0],'smallest excess of edges',r[1],flush=True)
    r=test3(-10**6); print('CONTROL g=0, the end of the plan may move down | bad nodes',r[0],'(must be > 0)',flush=True)
    print('peak MB %.0f'%mb())
