# Chain 2, lower bound for one hole (Section 5): reads a certificate (u on a list, G(b)) and checks all rows with its own code, in double precision.
# usage: python -I -B rows.py CERTIFICATE        (sets of sites are Python frozensets; the hole is at (0,0))
# Differences to chain 1: sets instead of bit maps; the closed formula (5.7) for the flips next to the hole; tables T2 and near/far groups are generated in other ways; rows of T3 with b <= 10 are checked one by one.
import sys, math, itertools, resource, time
from collections import Counter
T0=time.time()
f=open(sys.argv[1]); n,wf,J,lam,ka,e,r=[float(x) for x in f.readline().split()]
BM=80; G=[float(f.readline()) for _ in range(BM+1)]
U={}
for l in f:
    a=l.split(); U[frozenset(tuple(map(int,x.split(','))) for x in a[1:])]=float(a[0])
N4=((1,0),(0,1),(-1,0),(0,-1)); DG=((1,1),(1,-1),(-1,1),(-1,-1)); O=(0,0); NN=frozenset(N4)
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
def b_of(A,hole=True):
    return sum(1 for s in A for d in N4 if (q:=add(s,d)) not in A and not(hole and q==O))
def hop(A,d):                      # the hole goes to d; the electron from d goes to 0 and changes its relative spin
    B=set(A)
    if d in B: B.remove(d)
    else: B.add(O)
    return frozenset((x-d[0],y-d[1]) for x,y in B)
def fills(A,hole):
    if not hole: return (None,)
    k=len(NN&A); return (0,) if k<2 else ((1,) if k>2 else (0,1))
def uneven(A,y,v):                 # is the 3x3 block round y not constant, value v at the hole
    val=lambda p: v if (p==O and v is not None) else (1 if p in A else 0)
    a=val(y); return any(val(add(y,d))!=a for d in N4+DG)
def flips(A,hole=True):            # all flips that belong to the hole cluster: (new set, special?)
    fl=fills(A,hole); cand=set(A)
    for s in A:
        for d in N4+DG: cand.add(add(s,d))
    if hole: cand|=set(N4)|set(DG)
    done=set(); out=[]; k0=len(NN&A) if hole else 0
    for y in cand:
        for d in N4:
            z=add(y,d)
            if hole and (y==O or z==O): continue
            if (y in A)!=(z in A): continue
            key=(y,z) if y<z else (z,y)
            if key in done: continue
            done.add(key); near=hole and (y in NN or z in NN)
            if not near and not any(uneven(A,y,v) or uneven(A,z,v) for v in fl): continue
            B=A^{y,z}; out.append((B,near and (k0==2 or len(NN&B)==2)))
    return out
def hops_with_domino(A,d):         # vacuum dominoes that join when the hole goes to d
    fl=fills(A,True); S=set(DG)|{add(d,q) for q in N4+DG}; done=set(); out=[]
    for p in S:
        for q in N4:
            w=add(p,q)
            if O in(p,w) or p in NN or w in NN or (p in A)!=(w in A): continue
            key=(p,w) if p<w else (w,p)
            if key in done: continue
            done.add(key)
            if all(uneven(A,p,v) or uneven(A,w,v) for v in fl): continue
            out.append(hop(A^{p,w},d))
    return out
# ---- constants of the vacuum clusters (Section 4)
k6=ka**6; cor={1:0,2:1,3:2,4:4}
C=max(2/q*((4-q)/2*(ka**(6-4*q)+k6)+2*cor[q]*k6) for q in cor)
dom=frozenset({(9,9),(10,9)}); H=Counter(b_of(B,False)-6 for B,_ in flips(dom,False) if B)
Cd=sum(m*ka**D for D,m in H.items())/6; assert sum(H.values())==24
eta=rr=0.
for _ in range(9000):
    x=.87*lam*rr; den=1-lam*C*math.exp(eta); assert den>0; rr=lam*math.exp(eta)*Cd*(1+x)/den; eta=lam*(Cd*(1+x)+C*rr)
g1=lam/6*(1+.87*lam*rr); Mr=2*lam*k6*rr; er=lam*C*rr
touch=Counter(); a,b=(0,0),(1,0)
for p in itertools.product(range(-3,5),range(-3,4)):
    for d in((1,0),(0,1)):
        q=add(p,d)
        if {p,q}&{a,b}: continue
        if not any(-1<=s[0]<=2 and abs(s[1])<=1 for s in(p,q)): continue
        touch[sum(1 for s in(p,q) for t in(a,b) if abs(s[0]-t[0])+abs(s[1]-t[1])==1)]+=1
# ---- values of phi outside the list, and bounds for joined vacuum clusters
TOP=BM+70; g=[G[j] if j<=BM else G[BM]*r**(j-BM) for j in range(TOP+1)]; at=lambda L,j: L[min(max(j,0),TOP)]
def comps(A):
    A=set(A); out=[]
    while A:
        q=[A.pop()]; c=set(q)
        while q:
            s=q.pop()
            for d in N4:
                t=add(s,d)
                if t in A: A.remove(t); c.add(t); q.append(t)
        out.append(c)
    return out
gh=g[:]
for A,x in U.items():
    if not A: continue
    cs=comps(A)
    if len(A)>=4 or len(cs)>1 or (len(A)==2 and not(NN&A)): j=b_of(A); gh[j]=max(gh[j],x)
for j in range(TOP-1,-1,-1): gh[j]=max(gh[j],gh[j+1])
sup=lambda b,j0: max(at(gh,b+j)*ka**-j for j in range(j0,j0+45))
sf=g1*sum(m*ka**(6-2*c) for c,m in touch.items())+er; sh=g1*(9*ka**5+12*k6)+3*Mr*ka**-3
RH=[3*Mr*ka**-3*sup(b,5)+sup(b,10)*(math.exp(sh)-1-sh) for b in range(TOP+1)]
md=[g1*sum(m*at(gh,b+6-2*c) for c,m in touch.items())+er*sup(b,2) for b in range(TOP+1)]
MF=[md[b]+sup(b,4)*(math.exp(sf)-1-sf) for b in range(TOP+1)]
MH=[md[b]+8*g1*at(gh,b+6)+3*Mr*ka**-3*sup(b,5)+sup(b,4)*(math.exp(sf+sh)-1-sf-sh) for b in range(TOP+1)]
l2=lam*J/2; phi=lambda A,b: U[A] if A in U else at(g,b)
def rowsum(A,val=phi):
    s=0.
    for d in N4:
        B=hop(A,d); bb=b_of(B); s+=val(B,bb)+at(RH,bb)
        if lam:
            for B in hops_with_domino(A,d): s+=g1*phi(B,b_of(B))
    if lam:
        for B,sp in flips(A): bb=b_of(B); s+=l2*(val(B,bb)+at(MH if sp else MF,bb))
    return s
worst={};
def note(t,x,what):
    if x<worst.get(t,(9e9,0))[0]: worst[t]=(x,what)
# ---- T1
for A,x in U.items(): bb=b_of(A); note('T1',J+J/2*bb-rowsum(A)/x,(bb,len(A)))
print('T1 rows',len(U),'worst',worst['T1'],'%.0f s'%(time.time()-T0),flush=True)
# ---- T2: every configuration outside the list from which one event leads into the list; use the eight symmetries of the square
def canon(A):
    best=None
    for s1,s2,t in itertools.product((1,-1),(1,-1),(0,1)):
        B=tuple(sorted((s1*x,s2*y) if t else (s2*y,s1*x) for x,y in A))
        if best is None or B<best: best=B
    return best
sym=max((abs(U[A]-U[frozenset(c)])/U[A]) for A in U for c in(canon(A),)) if all(frozenset(canon(A)) in U for A in U) else None
reps={canon(A) for A in U}; seen=set(); cnt=0
def t2(A):
    global cnt
    if A in U: return
    c=canon(A)
    if c in seen: return
    seen.add(c); cnt+=1; bb=b_of(A); note('T2',J+J/2*bb-rowsum(A)/at(g,bb),(bb,sorted(A)))
farD=Counter(b_of(B,False)-6 for B,_ in flips(dom,False) if B)
for c in reps:
    A=frozenset(c); x=U[A]
    for d in N4: t2(hop(A,d))
    if not lam: continue
    done=set()
    for s in list(A)+[O]:
        for p in ((s[0]+i,s[1]+k) for i in range(-4,5) for k in range(-4,5) if abs(i)+abs(k)<=4):
            for d in N4:
                q=add(p,d)
                if O in(p,q) or (p in A)!=(q in A): continue
                key=(p,q) if p<q else (q,p)
                if key in done: continue
                done.add(key); t2(A^{p,q})
    bb=b_of(A); s=0.                # A together with one vacuum domino far away
    for d in N4:
        B=hop(A,d); j=b_of(B)+6; s+=at(g,j)+at(RH,j)
        for B in hops_with_domino(A,d): s+=g1*at(g,b_of(B)+6)
    for B,sp in flips(A): j=b_of(B)+6; s+=l2*(at(g,j)+at(MH if sp else MF,j))
    s+=l2*(x+at(MF,bb))+sum(m*l2*(at(g,bb+6+D)+at(MF,bb+6+D)) for D,m in farD.items())
    note('T2',J+J/2*(bb+6)-s/at(g,bb+6),(bb+6,'far domino',sorted(A)))
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>1.5e9: sys.exit('memory')
print('T2 rows (up to symmetry)',cnt,'symmetry defect of u',sym,'worst',worst['T2'],'%.0f s'%(time.time()-T0),flush=True)
# ---- T3, b <= 10 with everything within reach, and the pieces for larger b
polys=[set(),{frozenset({O})}]
for k in range(2,10):
    new=set()
    for P in polys[-1]:
        for s in P:
            for d in N4:
                t=add(s,d)
                if t in P: continue
                Q=P|{t}; mx=min(x for x,_ in Q); my=min(y for _,y in Q); new.add(frozenset((x-mx,y-my) for x,y in Q))
    polys.append(new)
print('polyominoes',[len(p) for p in polys[1:]],flush=True)
clus={p:[P for k in range(1,10) for P in polys[k] if b_of(P,False)==p] for p in(4,6,8,10,12)}
move=lambda P,x,y: frozenset((a+x,b+y) for a,b in P)
dist=lambda P,Q: min(abs(a-c)+abs(b-d) for a,b in P for c,d in Q)
hist=lambda A,hole: tuple(sorted(Counter((b_of(B,hole)-b_of(A,hole),sp) for B,sp in flips(A,hole)).items()))
base={frozenset()}
for k in range(2,10):
    for P in polys[k]:
        for a in P:
            A=frozenset((x-a[0],y-a[1]) for x,y in P if (x,y)!=a)
            if b_of(A)<=10: base.add(A)
near=set(base); shell=[(x,y) for x in range(-9,10) for y in range(-9,10)]
def extend(level):
    new=set()
    for A in level:
        room=10-b_of(A)
        for p in(4,6,8,10):
            if p>room: break
            for P in clus[p]:
                for x,y in shell:
                    Q=move(P,x,y)
                    if dist(Q,A|{O})<2 or dist(Q,A|{O})>3: continue
                    new.add(A|Q)
    return new
lev=base
while lev: lev=extend(lev)-near; near|=lev
kinds={}
for A in near:
    bb=b_of(A); D=tuple(sorted(b_of(hop(A,d))-bb for d in N4)); kinds[bb,A in U,D,hist(A,True) if lam else ()]=1
fars=set()
if lam:
    grp={P for p in clus for P in clus[p]}; lev=grp
    while lev:
        new=set()
        for A in lev:
            for p in(4,6,8):
                if b_of(A,False)+p>12: break
                for P in clus[p]:
                    for x,y in itertools.product(range(-12,13),repeat=2):
                        Q=move(P,x,y);
                        if 2<=dist(Q,A)<=3:
                            Z=A|Q; mx=min(a for a,_ in Z); my=min(b for _,b in Z); new.add(move(Z,-mx,-my))
        lev=new-grp; grp|=new
    fars={(b_of(A,False),hist(A,False)) for A in grp}
print('near sets',len(near),'types',len(kinds),'far groups types',len(fars),'%.0f s'%(time.time()-T0),flush=True)
def cut(p12): # least number of broken bonds in the ball of radius 5 with given values on the 12 sites: augmenting paths
    ball={(x,y) for x in range(-5,6) for y in range(-5,6) if 0<abs(x)+abs(y)<=5}; cap={}
    for s in ball:
        for d in N4:
            t=add(s,d)
            if t in ball: cap[s,t]=1
    src=[s for s in p12 if p12[s]]; snk={s for s in p12 if not p12[s]}; fl=0
    while 1:
        par={s:None for s in src}; q=list(src); end=None
        for s in q:
            for d in N4:
                t=add(s,d)
                if cap.get((s,t),0)>0 and t not in par:
                    par[t]=s; q.append(t)
                    if t in snk: end=t; break
            if end: break
        if not end: return fl
        fl+=1
        while par[end] is not None: s=par[end]; cap[s,end]-=1; cap[end,s]+=1; end=s
S12=[(x,y) for x in range(-2,3) for y in range(-2,3) if 0<abs(x)+abs(y)<=2]; pats=set(); memo={}
for bits in itertools.product((0,1),repeat=12):
    A=frozenset(s for s,v in zip(S12,bits) if v); c=canon(A)
    if c in memo: continue
    memo[c]=1; bb=b_of(A); D=tuple(sorted(b_of(hop(A,d))-bb for d in N4)); pats.add((cut(dict(zip(S12,bits))),D))
print('patterns',len(memo),'types',len(pats),flush=True)
V0=[at(g,b)+MF[b]*(lam>0) for b in range(TOP+1)]; V=V0[:]
for b in range(TOP-4,-1,-1): V[b]=max(V[b],2*V[b+2]-V[b+4])
def vv(b):
    if b>=0: return at(V,b)
    p=(-b)%2; return V[p]+(V[p]-V[p+2])*((p-b)//2)
v0=lambda b: 0. if b<0 else at(V0,b)
v3=lambda b: 0. if b<0 else at(g,b)+at(MH,b)
hp=lambda j: at(g,j)+((g1*(9*at(gh,max(j,0)+5)+12*at(gh,max(j,0)+6))+at(RH,j)) if lam else 0.)
slope=0.
for b in range(3,BM+31):
    c0=max(2/q*((4-q)/2*(vv(b+6-4*q)+vv(b+6))+2*cor[q]*vv(b+6)) for q in cor) if lam else 0.
    s=[-1.]*13
    for j,h in fars:
        if j<=b: s[j]=max(s[j],sum(m*v0(b+D) for (D,_),m in h))
    B=[-1.]*(b+1); B[0]=0.
    for j in range(4,b+1):
        if not lam: B[j]=0.; continue
        m=c0*j if j>12 else -1.
        for i in range(4,j+1):
            v=s[i] if i<=12 else c0*i
            if v>=0 and B[j-i]>=0: m=max(m,v+B[j-i])
        B[j]=m
    w=0.
    for (bn,inl,D,h) in kinds:
        j=b-bn
        if j<0 or (j==0 and inl) or 0<j<4 or B[j]<0: continue
        w=max(w,sum(hp(b+x) for x in D)+l2*(sum(m*(v3 if sp else v0)(b+x) for (x,sp),m in h)+B[j]))
    if b>10:
        de=[max(0.,vv(b+5-4*q)-vv(b+6-4*q)) for q in range(4)]
        ext=4*max(1.5*de[0],de[1],.5*de[2])+4*de[2]+2*de[3]+12*vv(b+5)+8*vv(b+6)+12*max(0.,v3(b-5)-v0(b-5)) if lam else 0.
        for bl,D in pats:
            if bl>b: continue
            m=max((c0*bn+B[b-bn] for bn in range(max(11,bl),b+1) if B[b-bn]>=0),default=-1.)
            if m>=0: w=max(w,sum(hp(b+x) for x in D)+l2*(m+ext))
    if w>0: note('T3',J+J/2*b-w/at(g,b),(b,));
    if b>BM+20: slope=max(slope,w/at(g,b)/b)
print('T3 worst',worst['T3'],'tail slope %.4f < J/2=%.4f %s'%(slope,J/2,slope<.45*J),'%.0f s'%(time.time()-T0))
low=min(v[0] for v in worst.values()); ok=low>=e-1e-7 and slope<.45*J
print('RESULT %s J %g lam0 %g checked: e >= %.7f, epsilon = e+J >= %.7f; claimed e %.7f %s'%(sys.argv[1].split('/')[-1],J,lam,low,low+J,e,'OK' if ok else 'FAIL')); sys.exit(0 if ok else 2)
