# All inequalities of the paper, cell by cell, at the 8 corners (every inequality is affine in the parameters after division by t').
# usage: conditions.py trial_states.txt DIR cells_LOG [number of cells, default 10]
# (1) the sums of the trial states are computed again by a second method; (2) eps; (3) cuts
import sys,re,math
JN=("J9","J11","J14","J20","J36","Jinf");pi=math.pi
def load(fn):
    d={}
    for l in open(fn):
        if l[:5]=="STATE": k=tuple(map(int,l.split()[1:3]));d[k]=[[],None]
        elif l[:4]=="SUMS": a=l.split()[1:];d[k][1]=tuple(map(int,a[:5]))+({int(z.split(":")[0]):int(z.split(":")[1]) for z in a[5].split(";")},)
        else:
            r,F,x=l.split("|");d[k][0].append((tuple(map(int,r.split())),frozenset(tuple(map(int,p.split(","))) for p in F.split()),int(x)))
    return d
def sums2(v):
    # amplitude f(r;F) for ORDERED holes (0, r); exchange together with the translation by r: f(-r;F-r) = -(-1)^{|r|} f(r;F). Only the second hole hops.
    f={}
    for r,F,x in v:
        f[(r,F)]=x;f[((-r[0],-r[1]),frozenset((a-r[0],b-r[1]) for a,b in F))]=-x*(-1)**((r[0]+r[1])%2)
    N=N1=N2=A=B=0;C={}
    for (r,F),x in f.items():
        q=r[0]**2+r[1]**2;N+=x*x;A+=x*x*(q==1);C[q]=C.get(q,0)+x*x
        B+=x*x*sum(1 for p in F for e in ((1,0),(-1,0),(0,1),(0,-1)) if (p[0]+e[0],p[1]+e[1]) not in F and (p[0]+e[0],p[1]+e[1]) not in ((0,0),r))
        for a in (-1,0,1):
            for b in (-1,0,1):
                y=(r[0]+a,r[1]+b)
                if (a,b)==(0,0) or y==(0,0): continue
                lab=y in F;G=set(F)-{y}
                if a*b!=0:
                    if lab: G.add(r)
                    N2+=x*f.get((y,frozenset(G)),0)
                else:
                    if not lab: G.add(r)
                    N1+=x*f.get((y,frozenset(G)),0)
    return N//2,N1,N2,A//2,B//2,{k:c//2 for k,c in C.items()}
def dweight(v):
    # weight of a trial state in the d_{x2-y2} class: projection (1/8) sum chi(g) f(g c), chi = -1 for quarter turns and diagonal reflections, +1 for the half turn and axis reflections
    f={}
    for r,F,x in v:
        f[(r,F)]=x;f[((-r[0],-r[1]),frozenset((a-r[0],b-r[1]) for a,b in F))]=-x*(-1)**((r[0]+r[1])%2)
    G=[(lambda p,s=s:((s[0]*p[1],s[1]*p[0]) if s[2] else (s[0]*p[0],s[1]*p[1])),-1 if s[2] else 1) for s in ((a,b,c) for a in (1,-1) for b in (1,-1) for c in (0,1))];o={}
    for (r,F),x in f.items():
        for g,ch in G:
            k=(g(r),frozenset(g(p) for p in F));o[k]=o.get(k,0)+ch*x
    return sum(z*z for z in o.values())/64/sum(x*x for x in f.values())
st=load(sys.argv[1]);same=True
for k,(v,s) in st.items(): same&=sums2(v)==s
print("trial states: %d, second computation of all sums agrees: %s"%(len(st),same));assert same;dw=min(dweight(v) for v,s in st.values());print("smallest weight of a trial state in the d-wave class: %.6f (needed: more than .23)"%dw);assert dw>.23
E2=lambda s,J,V,t,tp:(-t*s[1]+tp*s[2]+J/2*(8*s[0]-s[3]+s[4])+V*sum(c/math.sqrt(r) for r,c in s[5].items()))/s[0]
# minima of B from the log of program A or B
mn={};cell=None
for l in open(sys.argv[3]):
    m=re.match(r"cell (\w+)-(\w+) x(\d)",l)
    if m: cell=(JN.index(m[1]),int(m[3]))
    if "FAILS" in l: print("STAR CONDITION FAILS",cell);sys.exit(1)
    m=re.search(r"n=(\d) shapes.*J/9\):(.*)  smallest",l)
    if m: mn.setdefault(cell,{})[int(m[1])]=list(map(float,m[2].split()))
allok=len(mn)==(int(sys.argv[4]) if len(sys.argv)>4 else 10);fl=lambda x:math.floor(x*1e4)/1e4;fu=lambda x:math.ceil(x*1e4)/1e4;tot={"a":[],"c":[]}
# Annulus lemma with radius m: T = dist-2 up to dist = m, then 2m-2-dist; theta(zeta) = 0 for zeta <= 2, pi/2 for zeta = m-2; only bonds with dist <= 2m-3 are counted.
# cost kappa(z) of a state with zeta = z; at least u(z) unused broken bonds; loss of a pair s_m eps, s_m = max_z kappa(z)/((J/2)u(z)); also needed: kappa(z) <= J/2 - eps.
UU=lambda z:(0,1,3)[z] if z<3 else 4
def kap(th,z,p):
    f=lambda j:th[min(max(z+j,0),len(th)-1)];return 8*p["t"]*max(1-math.cos(f(j)-f(0)) for j in (-1,1))+8*p["tp"]*max(1-math.cos(f(j)-f(0)) for j in (-2,-1,1,2))
def smax(th,P): return max(kap(th,z,p)/(4.5*UU(z)) for p in P for z in range(1,len(th)))
def profile(m,P):
    th=[0.,0.,0.]+[pi/2*i/(m-4) for i in range(1,m-3)];s=smax(th,P);h=.1
    while m<=16 and h>2e-3:                                  # simple descent; any monotone profile is allowed
        imp=False
        for i in range(3,m-2):
            for d in (h,-h):
                q=list(th);q[i]=min(max(q[i]+d,q[i-1]),q[i+1]);v=smax(q,P)
                if v<s-1e-9: s,th,imp=v,q,True
        if not imp: h/=2
    assert max(kap(th,z,p)+p["eps"] for p in P for z in range(1,m-1))<=4.5
    return s
cR=lambda p,w:1.05*(2*p["t"]+4*p["tp"])*pi**2/(8*w*w)
for (a,b),M in sorted(mn.items()):
    cor=[(j,x,w) for j in JN[a:a+2] for x in (b,b+1) for w in ("lo","hi")];P=[]
    for i,(j,x,w) in enumerate(cor):
        J,V,t,tp,ut,us,e=map(float,open("%s/%s_x%d_%s.par"%(sys.argv[2],j,x,w)).read().split());u=J/9;s=st[(a,b)][1]
        # everything in units of J/9; 1e-4 for the four printed digits of the log
        P.append(dict(V=V/u,t=t/u,tp=tp/u,eps=(E2(s,J,V,t,tp)-e)/u,b1=M[1][i]-1e-4,b2=M[2][i],b3=M[3][i]-1e-4,b4=M[4][i]-1e-4))
    assert min(p["b2"] for p in P)>0 and min(p["eps"] for p in P)>=0
    bind=min(2*p["b1"]-p["eps"] for p in P);gap3=min(p["b1"]+min(p["b1"],p["b3"])-2*p["eps"] for p in P)
    SM={m:profile(m,P) for m in range(7,17)};sm=lambda b,q2:SM[min(16,int((b*(1-q2)+4)//4))] if (b*(1-q2)+4)//4<17 else max((p["t"]+4*p["tp"])*pi**2/(((b*(1-q2)+4)//4-4)**2*4.5) for p in P);c1=min(min(p["b4"],p["b1"]+p["b3"])-2*p["eps"] for p in P)
    # last piece R >= b_K with L/(4q) < b_K <= L/4, distances up to L/sqrt2, a cut of width at least b_K(1-1/q) above b_K. Left minus right side is A/b - B/b^2 - C between two values of b where
    # the radius m does not change, so its minimum over [z, z+1] is at an end: z and z+1 are tested with the radius of z. first(..) = smallest b from which on this holds (tested up to top)
    def first(q1,q2,q,top):
        def good(z):
            r=sm(z,q2)
            for b in (z,z+1):
                cc=max(1.05*(1+q2/2)**2*(p["t"]+2*p["tp"])*pi**2/((q2-q1)*b)**2/(2*p["b1"]) for p in P)+r
                if cc>=1 or any(4*p["V"]/(math.sqrt(1+q2**2/2)*4*q*b/math.sqrt(2))<=cR(p,b*(1-1/q))+2*cc*p["eps"] for p in P): return False
            return True
        return max([z+1 for z in range(50,top) if not good(z)],default=50)
    F={};best=None
    for a0 in (44,46,48,50,52,54,56):
        for q1 in (.17,.18,.19,.2):
            for q2 in (.3,.35,.4,.45,.5):
                if q1*a0<8 or a0*(1-q2)<24: continue
                # a pair with |r|_1 = 7: two diagonal hops of each hole lead to 9 and may enter the region of the cut in the pair size; cost at most c7 (0 if q1 a0 >= 9). |r|_1 <= 6: never.
                c7=lambda p:4*p["tp"]*(1-math.cos(pi/2*max(0.,9/a0-q1)/(q2-q1)))
                # size cut in lambda = r/R between q1 and q2 at R >= R0: per hop lambda changes by at most (change of r)/R (1 + q2/2), up to the factor 1.05
                cS=lambda p,R0:1.05*(1+q2/2)**2*(p["t"]+2*p["tp"])*pi**2/((q2-q1)*R0)**2
                for a1 in range(a0+12,a0+32,2):
                    for q in (1.25,1.4):
                        if (q1,q2,q) not in F: F[q1,q2,q]=first(q1,q2,q,1000)
                        if 4*q*max(a1,F[q1,q2,q])>485: continue
                        sb=[a0,a1]
                        while sb[-1]<2e4: sb.append(sb[-1]*q)
                        m=1e9;ccm=[max(cS(p,z)/(2*p["b1"]) for p in P)+sm(z,q2) for z in sb]   # cut in the pair size + annulus lemma; ratios of affine functions, largest at a corner; then 2 ccm eps is affine
                        for p in P:
                            m=min(m,2*p["b1"]+p["V"]/(q2*a1)-cS(p,a0)-cR(p,a1-a0)-2*c7(p)-2*p["eps"],     # C2: a pair with r >= 8 near the cut, R <= a1
                                  2*p["b1"]-cS(p,a1)-2*p["eps"],                                   # C2': the same for R >= a1
                                  4*p["V"]/math.sqrt(a1**2+24.5)-cR(p,a1-a0)-2*c7(p)-2*p["eps"])            # C3: two close pairs, R <= a1
                            for k in range(len(sb)-2):                                             # C4: two pairs, b_k <= R <= b_{k+2}
                                cc=ccm[k];cut=cR(p,sb[k+1]-sb[k])+cR(p,sb[k+2]-sb[k+1])+(2*c7(p) if k==0 else 0)
                                if cc>=1: m=-1;break
                                m=min(m,(4*p["V"]/math.sqrt(1+q2**2/2)/sb[k+2]-cut-2*cc*p["eps"])*sb[k+2]/sb[2])
                            if m<0: break
                        if best is None or m>best[0]: best=(m,a0,a1,q1,q2,q)
    m,a0,a1,q1,q2,q=best;b0=max(a1,first(q1,q2,q,20000))
    L0=math.ceil(4*q*b0);Lm=max(L0,globals().get("Lm",0))
    ok=bind>0 and gap3>0 and c1>0 and best[0]>0;allok&=ok
    print("cell %s-%s x%d | beta1 %.4f beta3 %.4f beta4 %.4f eps %.4f | (a) %.4f (c) %.4f | s_7 %.3f C1 %.4f C2-C4 %.4f a0=%d a1=%d q1=%.2f q2=%.2f q=%.2f L0=%d | %s"%(JN[a],JN[a+1],b,*(min(p[z] for p in P) for z in ("b1","b3","b4")),fu(max(p["eps"] for p in P)),fl(bind),fl(gap3),math.ceil(SM[7]*1e3)/1e3,fl(c1),fl(best[0]),*best[1:],L0,"OK" if ok else "FAIL"))
    tot["a"].append(bind);tot["c"].append(gap3)
print("all cells: (a) >= %.3f J/9, (c) >= %.3f J/9, L >= %d"%(math.floor(min(tot["a"])*1e3)/1e3,math.floor(min(tot["c"])*1e3)/1e3,Lm));print("ALL CONDITIONS HOLD" if allok else "NOT ALL")
