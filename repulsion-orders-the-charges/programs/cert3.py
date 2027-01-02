# cert3.py : third program, written from the statements of the lemmas only, by an AI run that had not seen cert1.py and cert2.cpp. Python 3 with numpy and scipy.
# Basis: signed orbits of the commuting involutions half-turn, reflection, spin exchange, particle-hole (only permutations in the spin form). Own interval class.
# usage: cert3.py BOXFILE "i,j,k" | cert3.py BOXFILE -   (box lines: Ulo Uhi wlo whi b ; V = max(U/2,0)+w). Output: one line for each box, OK or FAIL with the reason
import sys, math, time, resource, itertools
import numpy as np, scipy.sparse as sp, scipy.linalg as la
EPS=2.0**-53; inf=math.inf; na=math.nextafter
# ---------- intervals, outward rounding
class I:
    __slots__=("a","b")
    def __init__(s,a,b=None):
        s.a=float(a); s.b=float(a if b is None else b)
        if not s.a<=s.b: raise ValueError("bad interval")
    def __add__(s,o): o=J(o); return I(na(s.a+o.a,-inf),na(s.b+o.b,inf))
    __radd__=__add__
    def __neg__(s): return I(-s.b,-s.a)
    def __sub__(s,o): return s+(-J(o))
    def __rsub__(s,o): return J(o)+(-s)
    def __mul__(s,o):
        o=J(o); p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(na(min(p),-inf),na(max(p),inf))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=J(o)
        if o.a<=0<=o.b: raise Refuse("division by zero")
        p=[s.a/o.a,s.a/o.b,s.b/o.a,s.b/o.b]; return I(na(min(p),-inf),na(max(p),inf))
    def __rtruediv__(s,o): return J(o)/s
def J(x): return x if isinstance(x,I) else I(x)
class Refuse(Exception): pass
W=1e-14
def ex(x):
    x=J(x)
    if x.b>700: raise Refuse("exponent above 700")
    return I(math.exp(x.a)*(1-W),math.exp(x.b)*(1+W))
def lg(x):
    x=J(x)
    if x.a<=0: raise Refuse("log")
    f=lambda t,s: math.log(t)+s*(W+W*abs(math.log(t)))
    return I(f(x.a,-1),f(x.b,1))
def sq(x): x=J(x); m=0.0 if x.a<=0<=x.b else min(x.a*x.a,x.b*x.b); return I(max(0.0,na(m,-inf)),na(max(x.a*x.a,x.b*x.b),inf))
def rt(x):
    x=J(x)
    if x.a<0: raise Refuse("root")
    return I(max(0.0,na(math.sqrt(x.a),-inf)),na(math.sqrt(x.b),inf))
def pw(x,e):           # x>=0, e>0
    x=J(x)
    if x.a<0: raise Refuse("power")
    e=J(e); lo=0.0 if x.a==0 else ex(e*lg(x.a)).a; hi=0.0 if x.b==0 else ex(e*lg(x.b)).b
    return I(lo,hi)
def need(c,t):
    if not c: raise Refuse(t)
# ---------- ring of L sites, all 4^L states
def build(L):
    full=(1<<L)-1; by={}
    for m in range(1<<L): by.setdefault(bin(m).count("1"),[]).append(m)
    rot=lambda m,k: ((m<<k)|(m>>(L-k)))&full
    ref=lambda m: sum(((m>>i)&1)<<((-i)%L) for i in range(L))
    R=[ref(m) for m in range(1<<L)]; blocks=[]; done=set(); total=0
    for a in range(L+1):
        for d in range(L+1):
            orb={(a,d),(d,a),(L-a,L-d),(L-d,L-a)}
            if (a,d)!=max(orb): continue
            mult=len(orb); st=[(u,v) for u in by[a] for v in by[d]]; ix={s:i for i,s in enumerate(st)}; n=len(st)
            r,c=[],[]
            for i,(u,v) in enumerate(st):
                for j in range(L):           # bond (j,j+1): flips an antiparallel pair; L=2 would count both bonds
                    f=(1<<j)|(1<<((j+1)%L))
                    if bin(u&f).count("1")==1: r.append(i); c.append(ix[(u^f,v)])
                    if bin(v&f).count("1")==1: r.append(i); c.append(ix[(u,v^f)])
            T=sp.csr_matrix((np.ones(len(r)),(r,c)),shape=(n,n))
            q=np.array([[((u>>j)&1)+((v>>j)&1)-1 for j in range(L)] for u,v in st])
            c1=(1+q*np.roll(q,-1,axis=1)).sum(1).astype(float); c0=(q==0).sum(1).astype(float)
            gens=[lambda s:(R[s[0]],R[s[1]])]
            if L%2==0: gens.append(lambda s:(rot(s[0],L//2),rot(s[1],L//2)))
            if a==d: gens.append(lambda s:(s[1],s[0]))
            if 2*a==L and 2*d==L: gens.append(lambda s:(full^s[0],full^s[1]))
            elif a+d==L: gens.append(lambda s:(full^s[1],full^s[0]))
            P=[np.array([ix[g(s)] for s in st]) for g in gens]; k=len(P)
            G=[]
            for bits in itertools.product((0,1),repeat=k):
                p=np.arange(n)
                for t,z in enumerate(bits):
                    if z: p=P[t][p]
                G.append((bits,p))
            rep=np.min(np.array([p for _,p in G]),axis=0); reps=np.unique(rep)
            dimsum=0
            for chi in itertools.product((1,-1),repeat=k):
                # signed orbit sums of the representatives
                M=np.zeros((len(G),len(reps)),int); S=np.zeros(len(G))
                for g,(bits,p) in enumerate(G):
                    M[g]=p[reps]; S[g]=np.prod([chi[t] for t in range(k) if bits[t]]) if any(bits) else 1
                B=sp.csr_matrix((np.repeat(S,len(reps)),(M.ravel(),np.tile(np.arange(len(reps)),len(G)))),shape=(n,len(reps)))
                B.sum_duplicates(); nr=np.sqrt(np.asarray(B.multiply(B).sum(0)).ravel()); keep=nr>0.5
                B=B[:,keep]@sp.diags(1/nr[keep]); m=int(keep.sum()); dimsum+=m
                if m==0: continue
                tag=None
                if 2*a==L and a==d:
                    e=sum(1<<j for j in range(0,L,2)); o=full^e; i1,i2=ix[(e,e)],ix[(o,o)]
                    for nm,s in (("sum",1.0),("dif",-1.0)):
                        v=np.zeros(n); v[i1]=1; v[i2]=s
                        w=np.linalg.norm(B.T@v)**2
                        if w>1.999: tag=nm
                        elif w>1e-9: raise SystemExit("ordered pair not in one block")
                blocks.append((mult,(B.T@T@B).tocsr(),c1[reps[keep]],c0[reps[keep]],tag))
            assert dimsum==n; total+=mult*n
    assert total==4**L
    assert L%2 or sorted(str(b[4]) for b in blocks if b[4])==["dif","sum"]
    return blocks
RING={}
def ring(L):
    if L not in RING: RING[L]=build(L)
    return RING[L]
def mat(bl,U,V):
    A=bl[1].toarray(); A=(A+A.T)/2; i=np.arange(len(A)); A[i,i]+=V*bl[2]-U/2*bl[3]; return A
def eig(A,L,U,V,vec=False):
    """levels with a proved error: Q^T A Q = Lam + E Lam + Q^T R, Ostrowski for the factor Q"""
    n=len(A); rown=4*L+abs(V)*2*L+abs(U)/2*L           # bound of the row sums of |H|
    try: lam,Q=la.eigh(A,driver="evd")
    except la.LinAlgError: lam,Q=la.eigh(A,driver="ev")      # "evd" can stop without converging; the error bound below is computed from Q and does not use how Q was found
    g=(n+4)*EPS*1.1
    fA=np.linalg.norm(A); fQ=np.linalg.norm(Q)
    E=np.linalg.norm(Q.T@Q-np.eye(n))*1.01+g*fQ*fQ+1e-15; Rr=np.linalg.norm(A@Q-Q*lam)*1.01+g*fA*fQ+2*EPS*fQ*np.abs(lam).max()
    if not E<1e-3: raise SystemExit("bad eigenvectors")
    big=max(np.abs(lam).max(),1.0)*1.01
    err=1.01*((2.1*E*big+1.01*Rr)/(1-E))+200*EPS*rown
    return (lam,err,Q) if vec else (lam,err)
def sumexp(lam,err,b):          # interval of sum exp(-b lam)
    if len(lam)==0: return I(0.0)
    s=float(np.sum(np.exp(-b*lam))); k=(len(lam)+50)*EPS*4+1e-13*(1+abs(b)*float(np.abs(lam).max()))*0+4*EPS*(1+abs(b)*float(np.abs(lam[:1]).max()))*4
    return I(s*math.exp(-b*err)*(1-k-1e-13),s*math.exp(b*err)*(1+k+1e-13)+1e-300)
CA={}
def point(L,U,V,bs):
    """(Z(b), rest X(b), two lowest levels) for b in bs"""
    key=(L,U,V)
    if key not in CA:
        L0=[]
        for bl in ring(L):
            lam,err=eig(mat(bl,U,V),L,U,V); L0.append((bl[0],lam,err,bl[4]))
        CA[key]=L0
    L0=CA[key]; out={}
    for b in bs:
        Z=I(0.0); X=I(0.0)
        for m,lam,err,tag in L0:
            Z=Z+m*sumexp(lam,err,b); X=X+(sumexp(lam[1:],err,b) if tag else m*sumexp(lam,err,b))
        out[b]=(Z,X)
    return out
CB={}
def low(L,U,V):
    key=(L,U,V)
    if key not in CB: 
        r=[]
        for t in ("sum","dif"):
            bl=[x for x in ring(L) if x[4]==t][0]; lam,err,Q=eig(mat(bl,U,V),L,U,V,True); r.append((lam[0],err,Q[:,0].copy()))
        CB[key]=r
    return CB[key]
def trial(L,U,V,f,t):
    bl=[x for x in ring(L) if x[4]==t][0]; A=mat(bl,U,V); nn=float(f@f); e=float(f@(A@f))/nn
    return e+1e-11*(4*L+abs(V)*2*L+abs(U)/2*L)          # from above
# ---------- the rule of two levels (theorem "step" and lemmas), numbers = floats, results = upper ends
def R(v,e,t):
    need(0<=v<=0.04 and t<0.55 and e>=0,"lemma out v=%.3g t=%.3g e=%.3g"%(v,t,e)); rho=0.4; v,e,t=I(v),I(e),I(t)
    for f in (1,2):
        while True:
            p=I(rho)
            new=((v*(1-p)+e*t*t/(1-p))/(1-p-t)).b if f==1 else (0.5*(v+3*p*p+(e*t*t+2*t*p*p)/sq(1-p))).b
            if new<rho*(1-1e-6): rho=new
            else: break
    return rho
def pos(x): return max(0.0,x)
def sq3(S1,S2,G):
    need(G.b<0.25 and (S1+2*G).b<3,"lemma squares G=%.3g"%G.b); return G.b/(1-2*I(G.b)) if False else I(G.b)/(1-2*I(G.b))
def step(n,b,D):
    u,d,e1,e2,v=[I(x) for x in D]; need(D[0]<1 and D[1]<1,"u,d"); nu=2+1/I(n)
    S1=(1+e1)/2*sq(2+u); c=1-d; S2=(1-v)/2*sq(1+c*c)
    G=(1+e1)/2*sq(1+c+u)-S2 if (2*(1-v)*c*(1+c*c)).a>=((1+e1)*(2+u)).b else S1-S2
    s=I(sq3(S1,S2,G).b); x0=rt((S2-s*s)/2); x1=rt(S2-s*s-1); need(x0.a>0 and x1.a>0,"x1")
    o=1-pw(c,nu)+pw(u,nu); need((pw(x0,nu)+pw(x1,nu)-pw(s,nu)-o*o).a>0,"star"); need(s.b<1,"s")
    x=1-(pw(s,nu)+o*o)/pw(x0,nu); need(x.a>0,"x"); q=I(pw(I(x.a),2/nu).a); ux=s/x0; d_=pos((1-q).b); u_=sq(ux).b
    t1=((2+s*s)/sq(1+c*c)).b; t2=(1-sq((1+v)/(1-v))/2).a; need(t2>0,"t2"); best=None
    for it in range(6):
        T2=I(t2); rq=rt(q); SS1=(1+e2)/2*sq(2+ux); SS2=T2*sq(1+q)
        GG=(1+e2)/2*sq(1+rq+ux)-SS2 if (4*T2*rq*(1+q)).a>=((1+e2)*(2+ux)).b else SS1-SS2
        ss=I(sq3(SS1,SS2,GG).b); E1=pos((2*(2+ss*ss)/sq(1+q)-1).b); r=R(D[4],E1,t1); rho=I((2*I(r)*r/(1-v)).b); need(rho.b<1,"rho")
        best=(ss,E1,rho); nt=(sq(1-rho)/2).a
        if nt>t2*(1+1e-9): t2=nt
        else: break
    ss,E1,rho=best
    F=I(E1)+1-sq(1-rho); E2=pos((4*F/sq(1-rho)+8*sq(sq(rho/(1-rho)))).b)
    u4=sq(sq(u)); s4=sq(sq(s)); v4=pos((1-sq(S2-s*s)/sq(2+u4)).b); t4=((2+s4)/sq(1+sq(c*c))).b; e4=pos((2*(2+sq(sq(ss)))/sq(1+q*q)-1).b)
    r4=R(v4,e4,t4); rho4=2*I(r4)*r4/(1-I(v4)); need(rho4.b<1,"rho4"); v_=pos((1-sq(1-rho4)).b)
    # every even ring N, 2n <= N <= 4n
    v5=pos((1-sq((S2-s*s)/2)/sq(1+u*u/2)).b); t5=((2+s*s)/sq(1+sq(c*c))).b; e5=pos((2*(2+ss*ss)/sq(1+q*q)-1).b)
    r5=R(v5,e5,t5); rho5=2*I(r5)*r5/(1-I(v5)); need(rho5.b<1,"rho5")
    gap=(lg((1-I(v5))/(2*I(r5)))/b).a; spl=rt(I(e5)+1-sq(1-rho5))/(1-rho5)
    return (u_,d_,E1,E2,v_),gap,(r5,rho5.b,spl.b)
def run(n,b,D,A):
    gap=inf; bj=b; nj=n; path=[]
    for j in range(40):
        m=max(D)
        if m<=1e-11:
            return min(gap,(lg(1/(2400*I(m)))/bj).a),A-1e-6,path
        D1,g,(r5,rho5,spl)=step(nj,bj,D); gap=min(gap,g); path.append(g)
        u,d=I(D[0]),I(D[1]); uu,dd=I(D1[0]),I(D1[1]); e=(2*I(nj)-1)/nj; ee=(2*I(nj)-1)/(2*nj)
        f=(2*I(A)*sq(1-d)-3*(2+u)*pw(u,e))/(2+sq(sq(u))); need(f.a>0,"order f")
        f=f-spl-2*max(r5,rho5); need(f.a>0,"order f'")
        A=(((1+sq(1-dd))*f-3*(2+uu)*pw(uu,ee))/2).a; D=D1; bj*=2; nj*=2
    raise Refuse("no end")
# ---------- one box: higher levels at one corner p0 of the whole box, the two low levels on a grid refined by halving
def V_(U,w): return max(U/2,0)+w
def box(Ua,Ub,wa,wb,b,hs=(0.5,)):
    n=8; need(Ua>=0 or Ub<=0,"box crosses U = 0"); plus=Ua>=0
    U0=Ua if plus else Ub; V0=V_(U0,wa); need(V0>0,"V <= 0"); fine=all(map(math.isfinite,(Ua,Ub,wa,wb)))
    B=(b,2*b,4*b); P={L:point(L,U0,V0,B) for L in (6,8)}; Z7=point(7,U0,V0,(b,))[b][0].b
    hs=[h for h in hs if h<V0]; PH={h:{L:point(L,U0,V0-h,(b,))[b] for L in (6,7,8)} for h in hs}; l2=lg(2)
    def F(L,U,V,bb): l=low(L,U,V); return lg(ex(-bb*I(l[0][0]-l[0][1],l[0][0]+l[0][1]))+ex(-bb*I(l[1][0]-l[1][1],l[1][0]+l[1][1])))
    def cell(c):
        if fine:
            ua,ub,va,vb=c; cor=[(U,w) for U in (ua,ub) for w in (va,vb)]; Um,wm=(ua+ub)/2,(va+vb)/2; up={}; lo={}; C=range(4)
            for L in (6,8):
                f=low(L,Um,V_(Um,wm))
                for k,(U,w) in enumerate(cor):
                    V=V_(U,w); h=[trial(L,U,V,f[i][2],t) for i,t in enumerate(("sum","dif"))]
                    for bb in B:
                        up[L,bb,k]=(F(L,U,V,bb)+P[L][bb][1]/2).b; lo[L,bb,k]=(l2-I(bb)/2*(I(h[0])+h[1])).a
        else:
            C=(0,); up={(L,bb,0):lg(P[L][bb][0]).b for L in (6,8) for bb in B}; lo={(L,bb,0):l2.a for L in (6,8) for bb in B}
        def top(*terms): return max(sum((I(t)*(up if t>0 else lo)[L,bb,k] for t,L,bb in terms),I(0.0)).b for k in C)
        e1=pos((2*ex(top((1,8,2*b),(-2,8,b)))-1).b); e2=pos((2*ex(top((1,8,4*b),(-2,8,2*b)))-1).b)
        Pl=max(ex(-I(top((4,6,b),(-3,8,b)))).a, ex(l2-I(top((2,8,b)))).a)
        half=(-I(top((-0.5,6,b),(-0.5,8,b)))).a      # log sqrt(Z6 Z8) from below
        f47=I(4)/7; f37=I(3)/7; f87=I(8)/7
        lv=max((f47*up[6,b,k]-f37*lo[8,b,k]).b for k in C); Vs=ex(I(lv)-f87*l2+f87*lg(1+I(Z7)/ex(I(half)))).b
        need(Vs<1,"V* = %.3f"%Vs)
        h_=lambda y: ((1-I(Pl))/(1-I(y))-2*I(y)).b
        r=max(h_(Pl),h_(Vs)); need(r>=0 and (1-I(r)/Pl).a>Vs,"sign of kappa_1: V* = %.3f, r = %.3f"%(Vs,r)); v1=(I(Pl)-I(Vs)*Vs)/(1-I(Vs)); need(v1.a>0,"v1")
        u=(I(r)/Pl).b; d=pos((1-v1/Vs).b); eta=2*I(Vs)-1
        lz=max((-I(top((4,6,2*b),(-5,8,2*b),(4,8,b)))).a,(l2-I(top((4,8,b)))).a)
        v=pos((1-8*ex(I(lz))/sq(1+sq(eta))).b); D0=(u,d,e1,e2,v)
        # order at the start temperature, ring of 32 sites: derivative in V by a chord of length h below
        if fine:
            p0=(ua if plus else ub,va); p1=(ub if plus else ua,vb); V1=V_(*p1)
            q8=F(8,p1[0],V1,b).a; q6=lg(ex(F(6,p1[0],V1,b))+P[6][b][1]).b; zl=max((13*I(q8)-12*I(q6)).a,l2.a)
        else: p0=(U0,wa); zl=l2.a
        A=-1; zm=1+sq(sq(1-I(d)))
        for h in hs:
            Vh=V_(*p0)-h; hh=I(V_(*p0))-I(Vh)
            z6,z8=[(ex(F(L,p0[0],Vh,b))+PH[h][L][1]).b if fine else PH[h][L][0].b for L in (6,8)]; z7=PH[h][7][0].b
            zu=I(24)/7*lg((rt(I(z6)*z8)+z7)/2)+lg(z8); DD=((zu-zl)/(32*I(b)*hh)).b
            for y in (3,5,7):
                K=pw(I(u)/(1-I(d)),I(y-1)/8)
                if K.b>=1 or (1-y*I(DD)-K).a<=0: continue
                A=max(A,((zm*(1-y*I(DD)-K)-2*sq(I(u))*(2+I(u)))/(2-K*zm)).a)
        need(A>0,"order at the start")
        g,m2,path=run(n,b,D0,A); need(g>=0.3 and m2>=0.4,"gap %.3f order %.3f"%(g,m2)); return g,m2,D0,A,path
    if not fine: return cell(None)+(1,)
    todo=[(Ua,Ub,wa,wb,0)]; worst=None; cnt=0; area=0
    while todo:
        ua,ub,va,vb,dep=todo.pop()
        try: r=cell((ua,ub,va,vb))
        except Refuse as e:
            if dep>=MAXD: raise Refuse("cell U %g %g w %g %g: %s"%(ua,ub,va,vb,e))
            if (ub-ua)/2>=(vb-va): m=(ua+ub)/2; todo+=[(ua,m,va,vb,dep+1),(m,ub,va,vb,dep+1)]
            else: m=(va+vb)/2; todo+=[(ua,ub,va,m,dep+1),(ua,ub,m,vb,dep+1)]
            continue
        cnt+=1; area+=0.5**dep
        worst=r if worst is None else (min(worst[0],r[0]),min(worst[1],r[1]),tuple(map(max,worst[2],r[2])),min(worst[3],r[3]),max(worst[4],r[4],key=len))
    assert area==1.0
    return worst+(cnt,)
MAXD=14
if __name__=="__main__":
    lines=[l for l in open(sys.argv[1]) if l.strip() and not l.startswith("#")]
    ids=range(len(lines)) if sys.argv[2]=="-" else [int(x) for x in sys.argv[2].split(",")]
    hs=(0.5,); stop=float(sys.argv[3]) if len(sys.argv)>3 else inf; T0=time.time(); nb=nl=0     # third argument: no new box after so many seconds
    for i in ids:
        if time.time()-T0>stop: print("NEXT",i); break
        x=[float(t) for t in lines[i].split("#")[0].split()]; t0=time.time(); CA.clear(); CB.clear()
        key=" ".join(lines[i].split("#")[0].split())
        try: g,m2,D0,A,path,cnt=box(*x,hs=hs); bad=0; r="OK N 8 fine %d gap %.4f largest %.2e order %.4f s %.1f"%(cnt,g,max(D0),m2,time.time()-t0)
        except Refuse as e: bad=1; r="FAIL "+str(e)
        nb+=bad; nl+=1; print(key+" | "+r,flush=True)
        mb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
        if mb>280: sys.exit("peak above 280 MB")
    print("# lines %d failed %d peak MB %.0f"%(nl,nb,mb),file=sys.stderr)
