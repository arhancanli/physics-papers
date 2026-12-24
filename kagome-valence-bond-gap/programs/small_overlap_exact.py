# Exact bounds eps_R (rational numbers, square roots rounded up) for the regional matrices rho_R = N_R (1 + Delta_R), |Delta_R| <= eps_R, by the weighted row-sum test,
# and the resulting lower bound of the gap for overlaps tau = 2^-m (chains of 2m+1 spins) and for tau = 1/9, 1/10, 1/12.
import sys, itertools, collections
from fractions import Fraction as F
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def tri(q,r):
    out={};c=(2*q,2*r)
    for k in range(6):
        a=U[k];b=U[(k+1)%6]
        out[(3*c[0]+2*(a[0]+b[0]),3*c[1]+2*(a[1]+b[1]))]=((c[0]+a[0],c[1]+a[1]),(c[0]+a[0]+b[0],c[1]+a[1]+b[1]),(c[0]+b[0],c[1]+b[1]))
    return out
R2=F(141422,100000); R4=F(118921,100000); I4=F(840897,1000000)   # upper bounds of 2^(1/2), 2^(1/4), 2^(-1/4)
assert R2**2>2 and R4**4>2 and I4**4*2>1
def half(k): return F(1,2**(k//2)) if k%2==0 else R2/2**((k+1)//2)       # upper bound of 2^(-k/2)
def ratio(k): return (R4**k if k>=0 else I4**(-k))                        # upper bound of 2^(k/4)
def region(tris,recorded=()):
    """polynomial data: returns function tau -> eps.  recorded: legs whose arrow is recorded (no flips allowed)"""
    cnt=collections.defaultdict(list)
    for t,s in tris.items():
        for x in s: cnt[x].append(t)
    E=sorted(cnt); pos={x:i for i,x in enumerate(E)}; T=list(tris); legs=[pos[x] for x in E if len(cnt[x])==1]
    vm=[sum(1<<pos[x] for x in tris[t]) for t in T]
    first={pos[x]:cnt[x][0] for x in E}                                    # bit 1 = arrow to first triangle; for a leg: 1 = in
    ends=[[(T.index(t),(1 if t==cnt[x][0] else 0)) for t in cnt[x]] for x in E]
    # cycle space (relative): edge sets with 0 or 2 edges at every vertex
    cyc=[]
    def rec(i,c):
        if i==len(E): cyc.append(c); return
        for b in (0,1):
            c2=c|(b<<i); good=True
            for v,_ in ends[i]:
                if vm[v]<(1<<(i+1)) or (vm[v]>>(i+1))==0:
                    if bin(c2&vm[v]).count("1")%2: good=False
            if good: rec(i+1,c2)
    rec(0,0)
    D=[]
    def rec2(i,c):
        if i==len(E): D.append(c); return
        for b in (0,1):
            c2=c|(b<<i); good=True
            for v,_ in ends[i]:
                if (vm[v]>>(i+1))==0:
                    n=sum(1 for x in tris[T[v]] if ((c2>>pos[x])&1)==(1 if cnt[x][0]==T[v] else 0))
                    if n%2: good=False
            if good: rec2(i+1,c2)
    rec2(0,0); assert len(D)==len(cyc)
    rec_m=sum(1<<pos[x] for x in recorded)
    comps=[]                                                              # for each C: list of components (edges, vertices with third edge)
    for c in cyc:
        if c==0 or c&rec_m: continue
        left=c; L=[]
        while left:
            e=(left&-left).bit_length()-1; st=[e]; ed=1<<e; vs=set()
            while st:
                x=st.pop()
                for v,_ in ends[x]:
                    vs.add(v)
                    for y in range(len(E)):
                        if (vm[v]&c)>>y&1 and not ed>>y&1: ed|=1<<y; st.append(y)
            left&=~ed; th=[]
            for v in vs:
                m=vm[v]&~c; assert bin(m).count("1")==1; y=m.bit_length()-1; th.append((y,dict(ends[y])[v]))
            en=[y for y in legs if ed>>y&1]; assert len(en) in (0,2); L.append((bin(ed).count("1"),th,en))
        comps.append((bin(c).count("1"),L))
    lm=sum(1<<y for y in legs); rows=collections.defaultdict(lambda:collections.Counter()); NR=collections.Counter()
    for d in D:
        b=d&lm; NR[b]+=1; row=rows[b]
        for nf,L in comps:
            k2=0; mult=1; dw=0                                            # weight = mult * 2^(-k2/2) * 2^(dw/4)
            for ne,th,en in L:
                S=ne+sum(1 for y,bit in th if (d>>y&1)==bit)
                if not en: assert S%2==0; k2+=S-2                          # closed loop of S sites: 2*2^(-S/2)
                else:
                    k2+=S-1; ins=[(d>>y&1) for y in en]
                    if ins==[1,1]: mult*=2; dw-=2
                    elif ins==[0,0]: dw+=2
            row[(nf,k2,mult,dw)]+=1
    N=set(NR.values()); assert len(N)==1; N=N.pop()
    allrows={tuple(sorted(r.items())) for r in rows.values()}
    def eps(tau): return max(sum(F(n)*mult*half(k2)*ratio(dw)*tau**nf for (nf,k2,mult,dw),n in r) for r in allrows)/N
    return eps,N,len(D),len(legs)
star=tri(0,0); n1=tri(1,0); n2=tri(1,1); s=lambda T:{x for t in T.values() for x in t}
e=sorted(s(star)&s(n2)); assert len(e)==1
common=sorted(s(star)&s(n1)); assert len(common)==5
B1={k:v for k,v in star.items() if k in n1}; assert len(B1)==2
A1={k:v for k,v in star.items() if k not in B1}; d1=[x for x in s(A1) if x in s(B1)]; assert len(d1)==2
Rs=region(star); RB=region(B1); RA=region(A1,d1); RU=region({**star,**n1}); RV=region({**star,**n2}); Re=region(star,e)
print("fillings N, number of coverings, legs: star",Rs[1:],"two triangles",RB[1:],"A",RA[1:],"two nearest stars",RU[1:],"two stars with a common leg",RV[1:])
assert Rs[1]**2==RU[1]*RB[1] and Rs[1]**2==RV[1]
up=lambda x:F(int(x*10**9)+1,10**9)
def rt(x): y=up(F(int((float(x)**.5)*10**9)+2,10**9)); assert y*y>=x; return y
def bound(eab,ebc,eabc,eb,ea,ec): return eab+(1+eab)*ebc+eabc+eb*rt((1+ea)*(1+ec)*(1+eab)*(1+ebc))
for m in range(2,9):
    t=F(1,2**m); es,eB,eA,eU,eV,ee=[up(r[0](t)) for r in (Rs,RB,RA,RU,RV,Re)]
    c1=bound(es,es,eU,eB,eA,eA); c2=bound(es,es,eV,t,ee,ee); g=1-6*c1-6*c2
    print("m %d tau 1/%d  eps star %.6f, B %.6f, A %.6f, pair %.6f, leg pair %.6f | c1 <= %.6f  c2 <= %.6f | gap >= %.6f"%(m,2**m,es,eB,eA,eU,eV,c1,c2,g))
    if m==4: assert g>F(1,2); g4=g
for t in (F(1,9),F(1,10),F(1,12)):
    es,eB,eA,eU,eV,ee=[up(r[0](t)) for r in (Rs,RB,RA,RU,RV,Re)]; print("tau",t,"gap >= %.4f"%float(1-6*bound(es,es,eU,eB,eA,eA)-6*bound(es,es,eV,t,ee,ee)))
print("RESULT small_overlap_exact OK: gap >= %.4f for m = 4 (nine spins per chain), and more for larger m"%float(g4))
