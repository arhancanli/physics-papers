"""Test of the two-sheet argument for Haag duality (Section 5 of the paper), in the toric code (stabilisers, exact over F2).
Plane = square grid, qubits on edges.  M = plane (1) and fresh plane (2), cut along two slits a, b in the collars of a
cone and glued crosswise.  X' = ground state on M with trivial charge through the tube (loop l).  Questions:
 T1  has X' the same restriction to the untouched set W as the vacuum?   T2  does the new plane P' look like the vacuum?
Two stabiliser states with signs + have the same restriction to a set iff the subgroups supported there are equal."""
import resource
NX,NY=34,25
SL=[(16,17),(7,8)]                                   # slits between these rows
X0,X1=13,25                                          # slit columns
def sw(x,y0): return any(y0==s[0] for s in SL) and X0<=x<=X1
def build(glued,ell=True,x1=25,rim=True):
    global X1
    X1=x1; E={}; stars={}; pl=[]
    def edge(x,y,d,s):                               # edge from (x,y,s) to the right (d=0) or up (d=1); id and end sheet
        k=(x,y,d,s); E.setdefault(k,len(E))
        return E[k],(3-s if (glued and d==1 and sw(x,y)) else s)
    for s in (1,2):
        for x in range(NX):
            for y in range(NY):
                for d,(dx,dy) in enumerate(((1,0),(0,1))):
                    if x+dx<NX and y+dy<NY:
                        e,t=edge(x,y,d,s)
                        for v in ((x,y,s),(x+dx,y+dy,t)): stars[v]=stars.get(v,0)^(1<<e)
    seen=set()
    for s in (1,2):
        for x in range(NX-1):
            for y in range(NY-1):
                if (x,y,s) in seen: continue
                f=0; t=s
                while True:                          # lift of the boundary of the face, until it closes
                    seen.add((x,y,t))
                    e,_=edge(x,y,0,t); f^=1<<e
                    e,t2=edge(x+1,y,1,t); f^=1<<e
                    e,_=edge(x,y+1,0,t2); f^=1<<e
                    t3=[u for u in (1,2) if edge(x,y,1,u)[1]==t2][0]
                    e,_=edge(x,y,1,t3); f^=1<<e
                    t=t3
                    if t==s: break
                pl.append(f)
    Xs=list(stars.values()); Zs=pl
    if glued and ell:
        xm=19
        sh=lambda x,y:2 if (X0<=x<=X1 and 8<=y<=16) else 1
        z=0
        for y in range(1,NY-2): z^=1<<E[(xm,y,1,sh(xm,y))]; z^=1<<E[(1,y,1,1)]
        for x in range(1,xm): z^=1<<E[(x,NY-2,0,1)]; z^=1<<E[(x,1,0,1)]
        xx=0
        for y in range(2,NY-2): xx^=1<<E[(xm,y,0,sh(xm,y))]; xx^=1<<E[(1,y,0,1)]
        for x in range(2,xm+1): xx^=1<<E[(x,NY-3,1,1)]; xx^=1<<E[(x,1,1,1)]
        ev=lambda a,b:bin(a&b).count('1')%2==0
        assert all(ev(z,s) for s in Xs) and all(ev(xx,p) for p in Zs) and ev(xx,z)
        Xs=Xs+[xx]; Zs=Zs+[z]
    if rim:                                          # trivial flux through the outer rim of the fresh sheet
        q=0
        for x in range(NX-1): q^=1<<E[(x,0,0,2)]; q^=1<<E[(x,NY-1,0,2)]
        for y in range(NY-1): q^=1<<E[(0,y,1,2)]; q^=1<<E[(NX-1,y,1,2)]
        assert all(bin(q&s).count('1')%2==0 for s in Xs); Zs=Zs+[q]
    return E,Xs,Zs
def supported(rows,keep,remap):
    """canonical basis of the combinations of rows that vanish outside keep (bits), columns renamed"""
    B={}; good=[]
    for r in rows:
        while r&~keep:
            k=(r&~keep).bit_length()
            if k in B: r^=B[k]
            else: B[k]=r; r=0; break
        if r: good.append(r)
    C={}
    for q in good:
        r=0
        while q:
            b=q.bit_length()-1; q^=1<<b; r|=1<<remap[b]
        while r:
            k=r.bit_length()
            if k in C: r^=C[k]
            else: C[k]=r; break
    for k in sorted(C):
        for j in C:
            if j>k and (C[j]>>(k-1))&1: C[j]^=C[k]
    return sorted(C.values())
def compare(s0,s1,regionE):
    res=[]; names=list(regionE); num={n:i for i,n in enumerate(names)}
    for a,b in ((s0[1],s1[1]),(s0[2],s1[2])):
        k0=k1=0; r0={}; r1={}
        for n in names:
            e0=s0[0][n]; e1=s1[0][regionE[n]]; k0|=1<<e0; k1|=1<<e1; r0[e0]=num[n]; r1[e1]=num[n]
        A=supported(a,k0,r0); B=supported(b,k1,r1); res.append((len(A),len(B),A==B))
    return res
def edges1():
    for x in range(NX):
        for y in range(NY):
            for d,(dx,dy) in enumerate(((1,0),(0,1))):
                if x+dx<NX and y+dy<NY: yield (x,y,d),(x,y),(x+dx,y+dy)
arm=lambda p:9<=p[0]<=29 and (14<=p[1]<=19 or 5<=p[1]<=10)
belt=lambda p:3<=p[0]<=7 and 5<=p[1]<=19 or 3<=p[0]<=9 and (14<=p[1]<=19 or 5<=p[1]<=10)
L2=lambda p:p[0]<=8 and 11<=p[1]<=13                 # a second cone, lost as well
def W(G): return {k+(1,):k+(1,) for k,a,b in edges1() if not G(a) and not G(b)}
def newplane():
    S=lambda p:9<=p[0]<=15 and 5<=p[1]<=19; S2=lambda p:23<=p[0]<=29 and 5<=p[1]<=19
    sh=lambda p:2 if X0<=p[0]<=X1 and 8<=p[1]<=16 else 1
    return {k+(1,):k+(sh(a),) for k,a,b in edges1() if not any(f(q) for f in (S,S2) for q in (a,b))}
def step(sheet2=True):
    """W_j: what is untouched when the slits are made longer, from column 21 to column 25"""
    def G(v):
        x,y,s=v
        if s==1: return 17<=x<=30 and (14<=y<=19 or 5<=y<=10)
        return sheet2 and (x>=17 or x<=1 or y<=1 or y>=NY-2)
    out={}
    for k,a,b in edges1():
        for s in (1,2):
            t=3-s if (k[2]==1 and any(k[1]==r[0] for r in SL) and 13<=k[0]<=21) else s
            if not G(a+(s,)) and not G(b+(t,)): out[k+(s,)]=k+(s,)
    return out
if __name__=='__main__':
    vac=build(False); M=build(True); M0=build(True,ell=False)
    show=lambda t,r:print('%-72s X %s Z %s -> %s'%(t,r[0][:2],r[1][:2],'EQUAL' if r[0][2] and r[1][2] else 'DIFFERENT'))
    show('T1 one cone, horseshoe accessible (arms and belt), l trivial',compare(vac,M,W(lambda p:arm(p) or belt(p))))
    show('T2 new plane P\' without the two blocks S, S\'',compare(vac,M,newplane()))
    show('CONTROL no belt (arms only)',compare(vac,M,W(arm)))
    show('CONTROL two cones: belt interrupted by the second cone',compare(vac,M,W(lambda p:arm(p) or (belt(p) and not L2(p)))))
    show('CONTROL T2 without fixing the loop l',compare(vac,M0,newplane()))
    M21=build(True,x1=21); M25=build(True,x1=25)
    show('T3 step: slits made longer, same restriction to W_j',compare(M21,M25,step()))
    show('CONTROL T3 with the arms only, fresh sheet not used',compare(M21,M25,step(False)))
    show('CONTROL T1 without the rim condition',compare(vac,build(True,rim=False),W(lambda p:arm(p) or belt(p))))
    print('qubits',len(M[0]),'peak MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
