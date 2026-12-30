# tests_4.py: the counting facts of Sections 6 to 8 by enumeration on Z^3 and on random patterns of refusing cells (torus of 8^3 cells), in integer and rational arithmetic:
# the detours around an isolated cell (N_1 = 16, 54), the numbers N of the families of chains, the classes of pairs of cells, the exits, the balls, the factor 8, the kernel j and z/M.
# usage: python3 -I tests_4.py [control]
import itertools, random, sys
from fractions import Fraction as Fr
random.seed(3); ALL=[d for d in itertools.product((-1,0,1),repeat=3) if any(d)]; FACE=[d for d in ALL if sum(map(abs,d))==1]
add=lambda *t:tuple(map(sum,zip(*t))); neg=lambda t:tuple(-a for a in t); e1,e2=(1,0,0),(0,1,0); bad=0; n=0; CTL=len(sys.argv)>1 and sys.argv[1]=='control'      # control: too small numbers, wrong detours
def chk(ok,msg):
    global bad,n
    n+=1
    if not ok:
        bad+=1
        if not CTL and bad<9: print('BAD',msg)
def tree(kind,v):          # way from y+e1 to y+v through the 26 cells around y
    if v==e1: return [e1]
    if kind=='S': return [e1,add(e1,v),v] if v!=neg(e1) else [e1,add(e1,e2),e2,add(e2,neg(e1)),neg(e1)]
    return [e1,v] if v[0]>=0 else [e1,(0,)+v[1:],v] if any(v[1:]) else [e1,e2,v]
for kind,N1 in ((('S',15),('R',53)) if CTL else (('S',16),('R',54))):
    st=FACE if kind=='S' else ALL; use={}
    for v in st:
        P=tree(kind,v); chk(all(p in ALL for p in P) and P[-1]==v and all(tuple(b-a for a,b in zip(p,q)) in st for p,q in zip(P,P[1:])),'tree')
        for l in zip(P,P[1:]): use[frozenset(l)]=use.get(frozenset(l),0)+1
    chk(sum(k*k for k in use.values())==N1,'N_1'); print(kind,'N_1 =',sum(k*k for k in use.values()))
    # numbers N: (index, link) pairs through a given pair of cells, all directions of the pair
    def N(paths):          # paths starting from the cell y = 0 ; translations are free
        c={}
        for P in paths:
            for p,q in zip(P,P[1:]): d=tuple(b-a for a,b in zip(p,q)); d=max(d,neg(d)); c[d]=c.get(d,0)+1
        return max(c.values())
    nu=len(st); C1=[(a,(0,0,0),d) for a in st for d in st if a!=d]
    if kind=='S': ex=[(d,e) for d in st for e in st if sum(a*b for a,b in zip(d,e))==0]
    else: ex=[(d,p) for d in st for p in st if p!=d and tuple(a-b for a,b in zip(p,d)) in st]
    C2=[(a,(0,0,0),p) for a in st for d,p in ex if a!=p]; C3=[(a,(0,0,0),d,add(d,b)) for d in st if d>neg(d) for a in st for b in st if a!=d and b!=neg(d) and a!=add(d,b)]
    n1,n2,n3=N(C1),N(C2),N(C3); print(kind,'N(C1), N(C2), N(C3) =',n1,n2,n3,'| used',4*(nu-1),96 if kind=='S' else 1360,3*nu*nu,'| exits',len(ex)); chk((n1<=4*(nu-1) and n2<=(96 if kind=='S' else 1360) and n3<=3*nu*nu) if not CTL else (n1<4*(nu-1) and n2<(80 if kind=='S' else 1296)),'N')
L=8; cells=list(itertools.product(range(L),repeat=3)); md=lambda t:tuple(a%L for a in t); most=0; seen={}
for kind in 'SR':
    st=FACE if kind=='S' else ALL; bonds=[(y,md(add(y,d))) for y in cells for d in st if d>neg(d)]
    for dens in (.03,.1,.2,.35,.5,.65,.8):
        for rep in range(6):
            ref={y for y in cells if random.random()<dens}
            if len(ref)==len(cells): continue
            dist={y:0 for y in cells if y not in ref}; q=list(dist)
            for y in q:
                for d in st:
                    w=md(add(y,d))
                    if w not in dist: dist[w]=dist[y]+1; q.append(w)
            iso={y for y in ref if all(md(add(y,d)) not in ref for d in ALL)}; mult={}
            for y in iso:
                for a in ALL:
                    for d in st:
                        b=add(a,d)
                        if b in ALL and a<b: k=(md(add(y,a)),md(add(y,b))); mult[min(k),max(k)]=mult.get((min(k),max(k)),0)+1
            if mult: most=max(most,max(mult.values()))
            for y,w in bonds:
                ry,rw=y in ref,w in ref; chk(abs(dist[y]-dist[w])<=1,'distances')
                if y in iso or w in iso: chk(not(ry and rw),'T'); c='T'
                elif not ry and not rw: c='L0'
                else:
                    r=max(dist[y],dist[w]); c='C1' if r==1 and ry!=rw else 'C%s'%r
                    if ry!=rw: chk(r==1,'one accepts, r = 1')
                    if c=='C1': z=y if ry else w; chk(any(md(add(z,d)) in ref for d in ALL),'C1: a second refusing cell touches')
                    if r>=2:
                        for t in (y,w):
                            if dist[t]==r: chk(all(md(add(t,d)) in ref for d in itertools.product(range(1-r,r),repeat=3) if (sum(map(abs,d)) if kind=='S' else max(map(abs,d)))<=r-1),'ball')
                    if r==1 and ry and rw:
                        d=[v for v in st if md(add(y,v))==w][0]
                        if kind=='S': E=[v for v in FACE if sum(a*b for a,b in zip(v,d))==0]; exi=any(md(add(y,v)) not in ref and md(add(w,v)) not in ref for v in E); six=all(md(add(y,v)) in ref or md(add(w,v)) in ref for v in E); chk(exi or six,'six')
                        else:
                            com=[v for v in ALL if v!=d and tuple(a-b for a,b in zip(v,d)) in ALL]; exi=any(md(add(y,v)) not in ref for v in com)
                            cube=[tuple(u) for u in itertools.product(*[(0,x) if x else (0,1) for x in d])]; chk(exi or all(md(add(y,u)) in ref for u in cube),'cube')
                        c='C2' if exi else 'C3'
                seen[kind+c]=seen.get(kind+c,0)+1
chk(most<=(2 if CTL else 8),'eight'); print('largest number of isolated cells that share a pair of accepting cells:',most); print('classes seen',dict(sorted(seen.items())))
for R in range(13,20):     # the kernel j and z/M in case (R)
    m=(R+1)//2; M=m**3; b=Fr(m-1,2*m) if R%2 else Fr(m+1,2*m); w1=[Fr(sum(abs(i-j-d*m)<=R for i in range(m) for j in range(m)),m*m) for d in range(4)]
    chk(w1==[1,1,b,0] and Fr((2*R+1)**3-1,M)==(3+2*b)**3-Fr(1,M),'omega')
print('checks:',n,'violations:',bad); print(('RESULT CONTROLS REFUTED' if bad>=5 else 'RESULT BAD') if CTL else ('RESULT PASS' if not bad else 'RESULT BAD'))
