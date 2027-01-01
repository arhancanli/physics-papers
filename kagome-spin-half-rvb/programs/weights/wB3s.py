"""PROGRAM B3 (26 Dec 2026): independent check in Python integers of the pair rule of theorem version 3,
      sum_i p_i (V_new,i + allowance - V_old)  <=  q (cost of the unit - number of its coarse edges)     for every picture and every unit.
From wB2.py (chains grown edge by edge with bit masks, zones and shields from the patches themselves, plan costs by a recursion over rays); shares no line with wA3.cpp except the exact cells of shield.py.
usage: wB3.py WEIGHTFILE fT0 fT1 fT2 fTS f1 f2 [kmax l1max l2max l3max rays]     (96 weights in 1/1000 after the last line that begins with W; env T3=1: the pair {T_2,S_0} is replaced by the single steps T_2 and T_3 (loss fTS); MULT: weights times this factor (control))"""
import sys,os,time,functools; import numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from geo import D,QS,TR,edges_of,rot,mul,add
sys.setrecursionlimit(10000); t0=time.time()
w=[int(float(x)) for x in [l for l in open(sys.argv[1]).read().split('\n') if l.startswith('W ')][-1][1:].replace('|',' ').split()]; assert len(w)==96
MU=os.environ.get('MULT'); w=[2*int(float(MU)*x/2) for x in w] if MU else w
fT0,fT1,fT2,fTS,f1,f2=[round(float(x)*10000) for x in sys.argv[2:8]]; lim=[int(x) for x in sys.argv[8:]] or [8,8,6,3,6]; GM=int(os.environ.get('GM','1')); T3=os.environ.get('T3')=='1'
W4={(K,t,n,k):w[24*K+12*t+3*n+k] for K in range(4) for t in (0,1) for n in range(4) for k in range(3)}; assert all(W4[K,0,3,k]==W4[K,1,3,k] for K in range(4) for k in range(3)); assert all(x%2==0 for x in w)
UW=lambda K,t,n,k:W4[K,t,min(n,3),min(k//2,2)]; ENDLESS=1000
UNIT={0:[(((0,0),),fT0),(((0,1),),fT1),(((0,2),),fT2)],                                                     # block = steps (edge of the unit, step), loss
      1:[(((0,0),),fT0),(((0,1),),fT1)]+([(((0,2),),fT2),(((1,0),),fTS)] if T3 else [(((0,2),(1,0)),fTS)])+[(((1,1),(1,2)),f2)],
      2:[(((0,0),(0,1)),f2),(((0,2),(1,0)),f2),(((1,1),(1,2)),f2)], 3:[(((0,j),),f1) for j in range(3)]}; NE={0:1,1:2,2:2,3:1}
SNG=os.environ.get('SNG')=='1'       # 30 Dec 2026: all steps of the line one by one, loss f2
if SNG: UNIT[1]=UNIT[0]+[(((1,j),),f2) for j in range(3)]; UNIT[2]=[(((e,j),),f2) for e in (0,1) for j in range(3)]; UNIT[3]=[(((0,j),),f2) for j in range(3)]
for K in UNIT: assert [x for bl,_ in UNIT[K] for x in bl]==[(e,j) for e in range(NE[K]) for j in range(3)]
LZ=lambda bl:((0,2),(1,0)) if bl==((1,0),) and not SNG else bl        # the window T_3 lies in the union of the patches of the steps 2 and 0': same lost cell as the pair
ZI=sorted({LZ(bl) for K in UNIT for bl,_ in UNIT[K]}); ZN={bl:i for i,bl in enumerate(ZI)}; NZ=len(ZI)
@functools.lru_cache(None)
def corner(t,r,L):
    """cost of a run: L coarse edges and the overshoot; r = number of edges already behind (r = 0: starts at a corner of type t)"""
    if L==0: return 0
    c=0; left=L+1; n=r                       # edges of the run that are still to be cut, the overshoot is the last one
    if n==0: K=0 if left%2 else 1            # after the first edge: left-1 edges in S steps; even number left: the first edge is a unit of its own
    elif left%2: K=3
    else: K=2
    while left:
        c+=UW(K,t,n,left-1-1); left-=NE[K]; n+=NE[K]; K=2      # k = edges after the present one, overshoot not counted
    return c
@functools.lru_cache(None)
def last(t,r,L):
    if L==0: return 0
    c=0; n=r
    if n==0: c=UW(0,t,0,ENDLESS); n=1; L-=1
    while L>=2: c+=UW(2,t,n,ENDLESS); n+=2; L-=2
    return c+(UW(2,t,n,ENDLESS)//2 if L else 0)
cont=lambda F,L:max(F(0,2,L),F(1,2,L),F(0,3,L),F(1,3,L))
allow=max([0]+[corner(0,0,L-i)+corner(1,0,M+i)-corner(0,0,L)-corner(1,0,M) for L in range(2,21) for i in range(1,L) for M in range(2,17)])
def probs(fs):
    q=1; p=[]; m=len(fs)
    for i,x in enumerate(fs): p.append(q*x*10000**(m-1-i)); q*=10000-x
    return p,q
PRO={K:probs([x for _,x in UNIT[K]]) for K in UNIT}
def unitof(n,k,l):
    """unit that begins at the front: n edges of the ray behind, k edges after the next one"""
    if k<0: return None
    if not l: return 0 if n==0 else 2
    if n==0: return 1 if k%2==0 else 0
    return 2 if k%2==0 else (3 if n>=2 else None)
# forbidden zones from the fine patches
E0=edges_of(TR(QS)); shift=lambda E,o:{frozenset(add(p,o) for p in e) for e in E}; ED=[{frozenset(rot(p,d) for p in e) for e in E0} for d in range(6)]
ZONE=[]
for j in range(3):
    L=shift(E0,(j,0)); hit=set()
    for x in range(-7,8):
        for y in range(-7,8):
            for d in range(6):
                if any(shift(ED[d],add(mul((x,y),3),mul(D[d],t)))&L for t in range(3)): hit.add(((x,y),d))
    # live = in one of six half-planes (sides along the three directions), each as large as possible without a hit edge inside; dead = the rest
    half=[]
    for d in range(6):
        c=max(max(min(D[d][0]*o[1]-D[d][1]*o[0],D[d][0]*add(o,D[e])[1]-D[d][1]*add(o,D[e])[0]) for o,e in hit)+1,-9); half.append((d,c))
    ends={(x,y) for x in range(-9,10) for y in range(-9,10) if all(D[d][0]*y-D[d][1]*x<c for d,c in half)}
    assert all(o in ends or add(o,D[d]) in ends for o,d in hit); ZONE.append(frozenset(ends))
print('zones',[len(z) for z in ZONE],'allowance',allow,'%.0f s'%(time.time()-t0),flush=True)
st=lambda p,d,n=1:(p[0]+n*D[d%6][0],p[1]+n*D[d%6][1])
cross=lambda u,v:u[0]*v[1]-u[1]*v[0]                                                     # > 0: v to the left of u (lattice coordinates keep orientation)
bit=lambda p:1<<((p[0]+40)*80+p[1]+40)
def bits(ps):
    m=0
    for p in ps: m|=bit(p)
    return m
allz=ZONE[0]|ZONE[1]|ZONE[2]
import shield                                      # exact cells: which nodes to the left of a right corner stay usable
BASE=list(ZONE); BASE0=list(ZONE); ZONE=list(ZONE); SHZ={}; SHST={}
for n in (0,1,2):
    S0=(-n,0); M=shield.fine(add(S0,D[4]),1)|shield.fine(S0,1)
    for t in range(n): M|=shield.fine((-t-1,0),0)
    R=shield.study(n,1,'right')
    for j in range(3):
        k,s0=shield.deadnodes(n,j,R[j],M,set(BASE[j])); SHZ[n,j]=frozenset(k); SHST[n,j]=s0
BZ={-1:BASE0}; BZ.update({n:[SHZ[n,j] for j in range(3)] for n in (0,1,2)})
def blockzone(cl,bl):
    """dead nodes and the starts inside the shield after the loss of a block; the cell of a step on the second edge is seen from O_1, one edge farther from the corner"""
    z=set(); comp=[]
    for e,j in bl: c=cl+e if cl>=0 else -1; c=c if c<=2 else -1; zz={(x+e,y) for x,y in BZ[c][j]}; z|=zz; comp.append((zz,{(p[0]+e,p[1],d) for p,d in (SHST[c,j] if c>=0 else [])}))
    st_=set().union(*[u for _,u in comp]); return frozenset(z),[((x,y),d) for x,y,d in sorted(st_) if all((x,y) not in zz or (x,y,d) in u for zz,u in comp)]
ZB={(cl,i):blockzone(cl,bl) for cl in (-1,0,1,2) for i,bl in enumerate(ZI)}; print('blocks',ZI,'dead nodes without shield',[len(ZB[-1,i][0]) for i in range(NZ)],flush=True)
KL=lambda ty,n:n if ty==1 and n<=2 else -1
# chains: tuples (nodes from the front back, directions of the edges in time order, tips, starts, class (type, n), lowest direction, first corner)
CH=[]
def grow(nodes,dirs,tips,starts,kinds,extra):
    p=nodes[-1]
    if len(nodes)>1 and p not in allz: extra+=1
    if extra>=2: CH.append((nodes,dirs,tips,starts,kinds)); return
    for q,d,tp,s,kd in back(nodes,dirs,tips,kinds): grow(nodes+[q],dirs+[d],tips+tp,starts+s,kd,extra)
def back(nodes,dirs,tips,kinds,forb=0,forbtip=0,lo=-13):
    """all ways to add one older edge q->p of direction d; kinds = list of corner kinds from the front back"""
    p=nodes[-1]; out=[]; cur=dirs[-1] if dirs else 0; occ=set(nodes)|set(tips)|{(1,0)}
    for turn in ((0,) if False else (0,-1,-2,1)):                                        # d = cur + turn: turn -1,-2 = the path turned left at p, +1 = right corner
        d=cur+turn; q=st(p,d+3)
        if d<lo or q in occ or (forb and bit(q)&forb): continue
        if turn==0:
            out.append((q,d,[],[(q,d+1,0),(q,d+2,0)],kinds)); continue
        t=st(p,d)
        if t in occ or t==q or (forbtip and bit(t)&forbtip): continue
        run=0                                                                             # length of the newer ray
        for x in reversed(dirs):
            if x==cur: run+=1
            else: break
        if turn==1 and kinds and kinds[-1]==1 and run<2: continue                         # rays between two right corners have at least two edges
        if turn!=0 and not dirs and False: continue
        s=[(q,d+1,0),(q,d+2,0)]+([(p,d+2,0)]+([(t,d,2)] if st(t,d) not in occ else []) if turn==1 else [])
        out.append((q,d,[t],s,kinds+[1 if turn==1 else 0]))
    return out
grow([(0,0)],[],[],[],[],0)
def cls(dirs,kinds):
    n=0
    for x in dirs:
        if x==0 and (n<len(dirs)) and all(y==0 for y in dirs[:n+1]): n+=1
        else: break
    return n,(None if not kinds else kinds[0])
CH=[(c[0],c[1],c[2],c[3],c[4],cls(c[1],c[4]),bits(c[0]),bits(c[2]),min(c[1])) for c in CH]
SID={}; ST=[]
for c in CH:
    for x in c[3]:
        if x not in SID: SID[x]=len(ST); ST.append(x)
IDX=np.concatenate([[SID[x] for x in c[3]] for c in CH]); PTR=np.cumsum([0]+[len(c[3]) for c in CH])[:-1]; LAST=[(c[0][-1],c[1][-1]) for c in CH]; ENDS=sorted(set(LAST)); EID={x:i for i,x in enumerate(ENDS)}; ENDI=np.array([EID[x] for x in LAST])
NM=[c[6] for c in CH]; TMK=[c[7] for c in CH]; LOW=np.array([c[8] for c in CH]); RUN=np.array([c[5][0] for c in CH]); TY=np.array([-1 if c[5][1] is None else c[5][1] for c in CH]); CLS=np.array([KL(c[5][1],c[5][0]) for c in CH]); assert min(len(c[3]) for c in CH)>0
print('chains',len(CH),'different starts',len(ST),'%.0f s'%(time.time()-t0),flush=True)
# plans ahead
def plans():
    yield 7,(); yield 8,()
    for k in range(-1,lim[0]+1):
        cur=[()]
        for m in range(lim[4]):
            for c in cur: yield k,c+(7,)
            top=lim[m+1] if m<3 else 2; cur=[c+(l,) for c in cur for l in range(2,top+1)]
def shape(k,l,cut=False):
    p=(0,0); nd=[]; tips=[]; Z=[]; lines=[((0,0),0)]; d=0
    for _ in range(k+1): p=st(p,0); nd.append(p)
    Z.append(p)
    for L in l:
        tips.append(st(p,d)); d-=1; lines.append((p,d))
        for _ in range(L): p=st(p,d); nd.append(p)
        Z.append(p)
    end=p
    if not cut:
        for t in range(1,26): nd.append(st(p,d,t))
    ok=len(set(nd))==len(nd) and (0,0) not in nd and not set(tips)&set(nd)
    if k<0: nd.append((1,0))
    return nd,tips,Z,lines,d,end,ok
again=0; viol=0; pics=0; worst=None; none=0; cont_n=0; nplans=0; INF=10**15
PART=[int(x) for x in os.environ.get('PART','0/1').split('/')]; numb=-1
def onplan(k,l,cut):
    """all pictures of one plan ahead; cut: the plan goes on behind its last corner in an unknown way, only new plans that have joined it there are admitted"""
    global again,viol,pics,worst,none,cont_n,nplans
    nd,tips,Z,lines,g,end,ok=shape(k,l,cut); DN,DV_=(6,2) if cut else (int(os.environ.get('VM','40')),)*2
    if not ok or k<0: return
    nplans+=1; Fm,Tm=bits(nd),bits(tips); Fset=set(nd)
    def cost(j):
        z=ZL[j]; ldir={d:p for p,d in lines}
        @functools.lru_cache(None)
        def go(p,d,T):
            if d<g or d>14 or max(abs(p[0]),abs(p[1]))>28: return INF
            if cut and d==g: return 0 if T==1 and p==Z[-g-1] else INF
            if d in ldir and cross(D[d%6],(p[0]-ldir[d][0],p[1]-ldir[d][1]))<0: return INF     # right of the line of the old plan
            best=INF; q=p; F=last if d==g else corner; goal=D[(g+1)%6]
            for L in range(1,21):
                q=st(q,d)
                if q in z: break
                if d>0 and q in Fset: break                                                   # (gamma): a ray of direction > 0 contains no node of the old plan
                if d==g:
                    s=cross((q[0]-end[0],q[1]-end[1]),goal)                                       # 0 on the target line
                    if s==0:
                        if L>=3:
                            side=cross(D[d%6],(q[0]-end[0],q[1]-end[1])); best=(cont(last,L) if T==2 else last(1 if T==1 else 0,0,L))     # progress = x + y/2
                        break
                    if s>0: break
                    continue
                if T==1 and L<2: continue
                if st(q,d) in z: continue
                b=go(q,d-1,1)
                if b<INF: best=min(best,(cont(corner,L) if T==2 else corner(1 if T==1 else 0,0,L))+b)
            return best
        return go
    G=None; ZL=[ZB[-1,i][0] for i in range(NZ)]
    def channel(p,d,j):                                                                           # oldest ray antiparallel to ray i of the plan, on its left
        i=-3-d
        if i<0 or i>=len(l) or (i==0 and k<0) or p in ZL[j]: return INF
        u=D[(-i)%6]; c=cross(u,(p[0]-lines[i][0][0],p[1]-lines[i][0][1]))
        if c<1: return INF
        e=st(Z[i],-i+2,c); q=p; m=0
        while q!=e and m<21:
            q=st(q,-i); m+=1
            if q in ZL[j]: return INF
        if q!=e or m<1 or st(e,-i) in ZL[j]: return INF
        a,b=G[j](e,-i-1,0),G[j](e,-i-1,1)
        return INF if a>=INF or b>=INF else max(a,corner(0,0,m)+b)
    old={}
    for t in (0,1):
        for n in range(4):
            v=last(t,n,k+1) if not l else corner(t,n,k+1)
            for i,L in enumerate(l): v+=(0 if cut else last(1,0,L)) if i+1==len(l) else corner(1,0,L)
            old[t,n]=v
    def judge(c,n,ty,V,K,final=True):
        global viol,pics,worst
        hit=False; P,q=PRO[K]; ids=[ZN[LZ(bl)] for bl,_ in UNIT[K]]; kk=k if l else ENDLESS
        for t in ((0,1) if ty is None else (ty,)):
            nn=min(n,3); s=sum(P[i]*(V[z]+allow-old[t,nn]) for i,z in enumerate(ids))-q*(UW(K,t,nn,kk)-999*NE[K]); pics+=1
            if s>0 and not final: hit=True; continue
            if s>0: viol+=1
            r=s/q/1000
            if worst is None or r>worst[0]: worst=(r,(K,t,n,c),k,l)
        return hit
    def carry(nodes,dirs,tp,kinds,V,n,ty,K,depth):
        global none,cont_n
        ids=[ZN[LZ(bl)] for bl,_ in UNIT[K]]; miss=lambda V:max(V[z] for z in ids)>=INF
        if miss(V) and depth>DN: none+=1; return
        if not miss(V) and depth>DV_: judge(dirs,n,ty,V,K); return
        for q,d,t2,s,kd in back(nodes,dirs,tp,kinds,Fm|Tm,Fm,g-(13 if cut else GM)):
            cont_n+=1; W=list(V)
            for z in ids: W[z]=min([V[z]]+[G[z](a,b,T) for a,b,T in s if a not in ZL[z]]+[channel(q,d,z)])
            if miss(W): carry(nodes+[q],dirs+[d],tp+t2,kd,W,n,ty,K,depth+1)
            elif judge(dirs+[d],n,ty,W,K,False): carry(nodes+[q],dirs+[d],tp+t2,kd,W,n,ty,K,depth+1)
    for kl in (-1,0,1,2):
        ZL=[ZB[kl,i][0] for i in range(NZ)]; G=[cost(j) for j in range(NZ)]
        A=np.full((NZ,len(ST)),INF,dtype=np.int64); B=np.full((NZ,len(ENDS)),INF,dtype=np.int64); need=sorted({ZN[LZ(bl)] for K in {unitof(nn,k,l) for nn in range(4)}-{None} for bl,_ in UNIT[K]})
        for j in need:
            for i,(p,d,T) in enumerate(ST): A[j,i]=INF if p in ZL[j] else G[j](p,d,T)
            for i,(p,d) in enumerate(ENDS): B[j,i]=channel(p,d,j)
        V=np.stack([np.minimum(np.minimum.reduceat(A[j][IDX],PTR),B[j][ENDI]) for j in range(NZ)])
        for j in need: V[j]=np.minimum(V[j],min([G[j](p,d,0) for p,d in ZB[kl,j][1]]+[INF]))
        FT=Fm|Tm; sel=np.array([not(nm&FT) and not(tm&Fm) for nm,tm in zip(NM,TMK)])&(LOW>=g-(13 if cut else GM))&(CLS==kl)
        if l: sel&=~((TY==1)&(RUN+k+1<2))
        for nn in range(4):
            K=unitof(nn,k,l)
            if K is None: continue
            ids=[ZN[LZ(bl)] for bl,_ in UNIT[K]]; se=sel&(np.minimum(RUN,3)==nn); bad=se&(V[ids].max(0)>=INF); P,q=PRO[K]; kk=k if l else ENDLESS
            for i in np.nonzero(bad)[0]: c=CH[i]; carry(c[0],c[1],c[2],c[4],[int(x) for x in V[:,i]],c[5][0],c[5][1],K,1)
            good=np.nonzero(se&~bad)[0]
            for t in (0,1):
                m=good[(TY[good]==t)|(TY[good]==-1)]
                if not len(m): continue
                fl=np.array([sum(P[i]/q*float(V[z,x]+allow-old[t,nn]) for i,z in enumerate(ids)) for x in m]) if len(m)<50 else sum(P[i]/q*(V[z,m]+allow-old[t,nn]).astype(float) for i,z in enumerate(ids))
                rhs=UW(K,t,nn,kk)-999*NE[K]; pics+=len(m)
                for y in np.nonzero(fl>rhs-1e-3)[0]:            # exact decision with Python integers for everything near or above the line
                    x=m[y]; S=sum(P[i]*(int(V[z,x])+allow-old[t,nn]) for i,z in enumerate(ids))-q*rhs
                    if S>0: c=CH[x]; again+=1; pics-=1; fl[y]=-1e18; carry(c[0],c[1],c[2],c[4],[int(v) for v in V[:,x]],c[5][0],t,K,1)
                i=int(fl.argmax()); r=(fl[i]-rhs)/1000
                if worst is None or r>worst[0]: worst=(r,(K,t,nn,CH[m[i]][1]),k,l)
nodes=refined=leaves=0; badplans=[]
def tree(k,l,cut,depth):
    global viol,none,pics,worst,nodes,refined,leaves
    if len(badplans)>=int(os.environ.get('STOP','1000000')): return
    keep=(viol,none,pics,worst); worst=None; nodes+=1; onplan(k,l,cut); bad=viol>keep[0] or none>keep[1]
    if cut and bad:
        viol,none,pics,worst=keep; refined+=1
        if depth>=7: viol+=1; badplans.append((k,l,'cut')); return
        for f_ in (7,8): tree(k,l[:-1]+(f_,),False,depth)
        for o in range(2,11): tree(k,l[:-1]+(o,2),True,depth+1)
        return
    leaves+=1
    if bad: badplans.append((k,l))
    if worst is None or (keep[3] is not None and keep[3][0]>worst[0]): worst=keep[3]
# the beginning k = 0 is refined at once (l_1), k = 0, l_1 = 2 again (l_2): parts of equal size
roots=[(k,(2,),True) for k in range(1,10)]+[(7,(),False),(8,(),False),(0,(7,),False),(0,(8,),False),(0,(2,7),False),(0,(2,8),False)]+[(0,(o,2),True) for o in range(3,11)]+[(0,(2,o,2),True) for o in range(2,11)]
for i_,r_ in enumerate(roots):
    if i_%PART[1]==PART[0]: tree(*r_,0); print('  root',r_,'nodes',nodes,'pictures',pics,'violated',viol,'%.0f s'%(time.time()-t0),flush=True)
print('TREE nodes %d refined %d leaves %d, plans with violated pictures %d: %s'%(nodes,refined,leaves,len(badplans),badplans[:8]))
print('RESULT B3 part %d/%d%s: fT %s fTS %d f1 %d f2 %d (1/10000), plans ahead %d, pictures %d, continuations %d, continued because violated %d, violated %d, without plan %d, largest left minus right %.6f at (unit,type,n,chain) %s plan %s; allowance %d; %.0f s'%(PART[0],PART[1],' T3' if T3 else '',[fT0,fT1,fT2],fTS,f1,f2,nplans,pics,cont_n,again,viol,none,worst[0],worst[1],(worst[2],worst[3]),allow,time.time()-t0))
