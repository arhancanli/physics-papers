# cert1.py N BOXES FROM TO OUT : program 1, rigorous. BOXES: lines "U1 U2 w1 w2 b" (inf allowed), V = max(U/2,0)+w. Every line is closed on the whole box or reported.
# A box counts only if the gap proved on it is at least GMIN (environment, default 0.3, units of t).
# Levels: LAPACK eigenvectors with residual bounds (floating point with explicit rounding constants); everything after that: ball arithmetic (python-flint, 80 bits), upper ends only.
import sys,os,time,resource,math,numpy as np
from flint import arb,ctx
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import ring
ctx.prec=80; I=math.inf; EPS=2.3e-16; hf=arb(1)/2
def U_(x): return arb(x.upper())             # exact ball at the upper end
def D_(x): return arb(x.lower())
def amax(l): return max((U_(x) for x in l),key=lambda y:float(y)) if len(l)<2 else __import__('functools').reduce(lambda a,b:a.max(b),[U_(x) for x in l])
def amin(l): return -amax([-x for x in l])
def eig(A,eA,vec=False):                     # ascending floats l and e with |true level_i - l_i| <= e
    n=A.shape[0]; l,X=np.linalg.eigh(A); c=8*(n+8)*EPS; F=lambda M:float(np.sqrt((np.abs(M)**2).sum()))*(1+1e-10)
    fx=F(X); mx=float(np.abs(l).max()); r=F(A@X-X*l)+c*(F(A)*fx+mx*fx); d=F(X.conj().T@X-np.eye(n))+c*fx*fx
    if d>.01: raise RuntimeError('eigenvectors')
    e=(r+2*d*mx)/(1-d)*(1+1e-10)+eA; return (l,e,X) if vec else (l,e)
def Wd(c1,c0,U,w): return (max(U/2,0)+w)*c1-U/2*c0
class Cert:
    def __init__(s,N):
        s.N=N; s.B={L:list(ring.blocks(L)) for L in (N-2,N-1,N)}
        s.G={L:[(T.toarray().real,c1,c0) for m,k,T,c1,c0 in s.B[L] if (c1==0).any()] for L in (N-2,N)}; assert all(len(g)==2 for g in s.G.values()); s.Q={}; s.S={}; s.small=s if N<=8 else Cert(8)
    def eA(s,L,U,w): return 1e-12+8*EPS*(abs(U)*L+2*L*(max(U/2,0)+w))    # entries of T are right to 1e-14, rows have at most 4L entries; diagonal: three roundings
    def rest(s,L,U,w):                       # lower bounds of all levels but the lowest of each ordered block (even L), all levels (odd L), with multiplicity
        E=[];M=[]
        for m,k,T,c1,c0 in s.B[L]:
            l,e=eig(T.toarray()+np.diag(Wd(c1,c0,U,w)),s.eA(L,U,w)); l=l-e*(1+1e-12)
            if L%2==0 and (c1==0).any(): l=l[1:]
            E.append(l); M.append(np.full(len(l),float(m)))
        E,M=np.concatenate(E),np.concatenate(M); i=np.argsort(E); E,M=E[i],M[i]; P=[]
        # group the levels: first 400 one by one, the others by the lowest of their group
        for a in range(min(400,len(E))): P.append((float(E[a]),float(M[a])))
        for a in range(400,len(E),200): P.append((float(E[a]),float(M[a:a+200].sum())))
        return lambda b:U_(sum((arb(m)*(-b*arb(e)).exp() for e,m in P),arb(0)))
    def low(s,L,U,w):                        # lower bounds of E_0, E_1 (lowest level of each ordered block)
        k=(L,U,w)
        if k not in s.Q:
            r=[]
            for T,c1,c0 in s.G[L]: l,e=eig(T+np.diag(Wd(c1,c0,U,w)),s.eA(L,U,w)); r.append(arb(float(l[0]-e*(1+1e-9)))-arb(1e-12))
            s.Q[k]=r
        return s.Q[k]
    def trial(s,L,U,w):                      # (t,c1,c0): upper bounds of <T>, and intervals of <c1>, <c0> in one vector per block
        k=(L,U,w,'v')
        if k not in s.Q:
            r=[]
            for T,c1,c0 in s.G[L]:
                x=np.linalg.eigh(T+np.diag(Wd(c1,c0,U,w)))[1][:,0]; n=len(x); c=8*(n+8)*EPS; nn=arb(float(x@x),c*1.01)
                r.append((arb(float(x@(T@x)),c*20*L+1e-12)/nn,arb(float((x*x)@c1),c*2*L+1e-13)/nn,arb(float((x*x)@c0),c*2*L+1e-13)/nn))
            s.Q[k]=r
        return s.Q[k]
    def data(s,b,X,bx):
        U1,U2,w1,w2=bx; n=s.N; cor=U1 if U1>=0 else U2; fin=max(U2,-U1,w2)<I; X6,Z7,X8=X; L2=arb(2).log()
        lse=lambda e,b:((-b*e[0]).exp()+(-b*e[1]).exp()).log()
        if fin:
            P=[(U,w) for U in (U1,U2) for w in (w1,w2)]; tr=s.trial(n,(U1+U2)/2,(w1+w2)/2)
            up=lambda L,b:[lse(s.low(L,*p),b) for p in P]; V=lambda p:arb(max(p[0]/2,0))+arb(p[1])
            lo=lambda b:[L2-b/2*sum((t+V(p)*c1-arb(p[0])/2*c0 for t,c1,c0 in tr),arb(0)) for p in P]
        else: up=lambda L,b:[lse(s.low(L,cor,w1),b)]; lo=lambda b:[L2]
        a6,a8,l8,A6,A8,L8=up(n-2,b),up(n,b),lo(b),up(n-2,2*b),up(n,2*b),lo(2*b); h=arb(n)/2; J=range(len(a8))
        if fin: t1=[(1+h)*l8[j]-h*a6[j]-h*X6(b)/2 for j in J]; t2=[(1+h)*L8[j]-h*A6[j]-h*X6(2*b)/2 for j in J]
        else: t1=t2=[L2]
        PP=D_((amin([t1[j]-2*a8[j] for j in J])-X8(b)).exp()); mn=amin(l8); q=arb(n)/(n-1)
        V=U_(((((amax([a6[j]/2-(hf-arb(1)/n)*l8[j] for j in J])+X6(b)/4).exp()+Z7(b)*(-mn/q).exp())/2).log()*q).exp()); et=2*V-1
        if not V<1: return None
        hh=lambda y:(1-PP-2*y*(1-y))/(1-y); r=amax([hh(PP),hh(V),arb(0)]); u=U_(r/PP); v1=(PP-V*V)/(1-V)
        if not(V<1-u and v1>0): return None
        e1=2*(amax([A8[j]-2*l8[j] for j in J])+X8(2*b)/2).exp()-1; B8=up(n,4*b); e2=2*(amax([B8[j]-2*L8[j] for j in J])+X8(4*b)/2).exp()-1
        v=1-8*(amin([t2[j]-4*a8[j] for j in J])-2*X8(b)).exp()/(1+et*et)**2; z=arb(0); m=lambda x:U_(x.max(z))
        return m(u),m(1-v1/V),m(e1),m(e2),m(v)
def order(C,n,b,x,bx,ORD,dep=0):             # lower bound A of the staggered order (Lemma 7) on the box; x = the five numbers valid on it; best of three secants h; split if below ORD
    C0=C; U1,U2,w1,w2=bx; fin=max(U2,-U1,w2)<I; cor=U1 if U1>=0 else U2; far=U2 if U1>=0 else U1; B=arb(b); best=None; L2=arb(2).log()
    F=lambda e:((-B*e[0]).exp()+(-B*e[1]).exp()).log(); N4=4*n; n0=min(n,8); C=C.small
    if fin:
        tr=C.trial(n0,far,w2); V=arb(max(far/2,0))+arb(w2); hi=[t+V*c1-arb(far)/2*c0 for t,c1,c0 in tr]; l8=F(hi); l6=F(C.low(n0-2,far,w2))+C.X6c/2; lo=l8+arb(N4-n0)/2*(l8-l6)
    else: lo=L2
    for f in (.12,.2,.3):
        h=f*w1; w=w1-h; k=(cor,w,b)
        if k not in C.S:
            r6,r7,r8=(C.rest(K,cor,w)(B) for K in (n0-2,n0-1,n0)); S6=F(C.low(n0-2,cor,w)).exp()+r6; S8=F(C.low(n0,cor,w)).exp()+r8; C.S[k]=U_(arb(N4-n0)/(n0-1)*(((S6*S8).sqrt()+r7)/2).log()+S8.log())
        D=U_((C.S[k]-lo)/(N4*B*(arb(w1)-arb(w))).max(arb(0))); y=iterate(n,b,x,D)
        if y is not None and (best is None or y>best): best=y
    if fin and dep<6 and (best is None or best<ORD):
        if (U2-U1)/4>(w2-w1): m=(U1+U2)/2; P=[(U1,m,w1,w2),(m,U2,w1,w2)]
        else: m=(w1+w2)/2; P=[(U1,U2,w1,m),(U1,U2,m,w2)]
        y=[order(C0,n,b,x,q,ORD,dep+1) for q in P]; z=None if None in y else min(y)
        if z is not None and (best is None or z>best): best=z
    return best
def iterate(n,b,x,D):
    u,d,e1,e2,v=x; A=None; o=arb(1); zm=1+(1-d)**4
    for y in range(3,n,2):
        ka=U_(((u/(1-d)).log()*(y-1)/n).exp()) if u>0 else arb(0); nu=1-y*D-ka
        if nu>0:
            a=D_((zm*nu-2*u*u*(2+u))/(2-ka*zm))
            if A is None or a>A: A=a
    if A is None or not A>0: return None
    b=arb(b)
    try:
        for i in range(40):
            u,d,e1,e2,v=x; m=max(float(t.upper()) for t in x)
            if m<=1e-11: return float((A-arb(1e-6)).lower())
            ex={}; x1,g=step(n,x,b,ex)
            if g is None: return None
            r5,ro=ex['r5'],U_(2*ex['r5']**2/(1-ex['v5'])); De=U_(((ex['e5']+1-(1-ro)**2).max(arb(0))).sqrt()); tv=De/(1-ro)+2*amax([r5,ro])
            pw=lambda z,p:(z.log()*p).exp() if z>0 else arb(0)
            g0=(2*A*(1-d)**2-3*(2+u)*pw(u,arb(2*n-1)/n))/(2+u**4); u1,d1=x1[0],x1[1]
            A=D_(((1+(1-d1)**2)*(g0-tv)-3*(2+u1)*pw(u1,arb(2*n-1)/(2*n)))/2)
            if not A>0: return None
            x=x1; n*=2; b=2*b
    except No: pass
    return None
class No(Exception): pass
def sq(S1,S2,G):
    G=U_(G.max(arb(0)))
    if not(G<.25 and 3-2*G>S1): raise No
    s=U_(G/(1-2*G)); x1=D_(S2-s*s-1)
    if not x1>0: raise No
    return s,D_(((S2-s*s)/2).sqrt()),D_(x1.sqrt())
def R(v,e,t):
    if not(v<=.04 and t<.55): raise No
    r=arb(.4)
    for i in range(25): x=U_((v*(1-r)+e*t*t/(1-r))/(1-r-t)); r=x if x<r else r
    for i in range(25): x=U_((v+3*r*r+(e*t*t+2*t*r*r)/(1-r)**2)/2); r=x if x<r else r
    return r
def step(n,x,b,ex=None):                             # Theorem 1; also the gap and the splitting of every even ring with 2n..4n sites at inverse temperature b (Lemma "every")
    u,d,e1,e2,v=x; nu=2+arb(1)/n; S1=U_((1+e1)*(2+u)**2/2); S2=D_((1-v)*(1+(1-d)**2)**2/2); G=S1-S2
    if 2*(1-v)*(1-d)*(1+(1-d)**2)>=(1+e1)*(2+u): G=(1+e1)*(2-d+u)**2/2-S2
    s,x0,x1=sq(S1,S2,G); pw=lambda y:(y.log()*nu).exp() if y>0 else arb(0); o=1-pw(1-d)+pw(u+arb(1e-30))
    if not pw(x0)+pw(x1)-pw(s+arb(1e-30))>o*o: raise No
    y=D_(1-(pw(s+arb(1e-30))+o*o)/pw(x0))
    if not y>0: raise No
    q=D_((y.log()*2/nu).exp()); d_=U_(1-q); u_=U_((s/x0)**2); dn=1-q.sqrt(); t1=U_((2+s*s)/(1+(1-d)**2)**2); t2=D_(1-((1+v)/(1-v))**2/2)
    for i in range(4):
        A=(1+e2)*(2+s/x0)**2/2; B=t2*(1+q)**2; g=A-B
        if 4*t2*q.sqrt()*(1+q)>=(1+e2)*(2+s/x0): g=(1+e2)*(2-dn+s/x0)**2/2-B
        s2,_,_=sq(A,B,g); e1_=U_((2*(2+s2*s2)/(1+q)**2-1).max(arb(0))); r=R(v,e1_,t1); r_=U_(2*r*r/(1-v)); z=D_((1-r_)**2/2); t2=z if z>t2 else t2
    if not r_<.3: raise No
    DD=e1_+1-(1-r_)**2; e2_=U_(4*DD/(1-r_)**2+8*r_**4/(1-r_)**4); v4=U_((1-(S2-s*s)**2/(2+u**4)**2).max(arb(0))); t4=U_((2+s**4)/(1+(1-d)**4)**2); e4=U_((2*(2+s2**4)/(1+q*q)**2-1).max(arb(0)))
    r4=R(v4,e4,t4); r4_=U_(2*r4*r4/(1-v4)); gap=None
    try:
        v5=U_((1-((S2-s*s)/2)**2/(1+u*u/2)**2).max(arb(0))); t5=U_((2+s*s)/(1+(1-d)**4)**2); e5=U_((2*(2+s2*s2)/(1+q**2)**2-1).max(arb(0))); r5=R(v5,e5,t5)
        if ex is not None: ex.update(r5=r5,v5=v5,e5=e5)
        gap=float((((1-v5)/(2*r5+arb(1e-300))).log()/b).lower()) if r5>0 else 1e9
    except No: pass
    return (u_,d_,e1_,e2_,U_(1-(1-r4_)**2)),gap
def closes(n,x,b):                           # (gap of every even ring with at least 2n sites) or None
    g=I; b=arb(b)
    try:
        for i in range(40):
            m=max(float(y.upper()) for y in x)*(1+1e-12)
            if m<=1e-11: return min(g,float((-(2400*arb(max(m,1e-200))).log()/b).lower()))
            x,h=step(n,x,b)
            if h is None: return None
            g=min(g,h); n*=2; b=2*b
    except No: pass
    return None
if __name__=='__main__':
    GMIN=float(os.environ.get('GMIN','0.3')); N=int(sys.argv[1]); L=[tuple(float(y) for y in l.split()[:5]) for l in open(sys.argv[2]) if l.strip() and l[0]!='#'][int(sys.argv[3]):int(sys.argv[4])]; out=open(sys.argv[5],'a'); t0=time.time(); C=Cert(N); bad=0
    done=set(l.split(' | ')[0] for l in open(sys.argv[5]))
    for bx in L:
        key=' '.join('%.17g'%y for y in bx)
        if key in done: continue
        U1,U2,w1,w2,b=bx; cor=U1 if U1>=0 else U2; C.Q={}; C.small.Q={}; C.small.S={}; t1=time.time(); top5=[arb(0)]*5; ORD=float(os.environ.get('ORD','0.4')); X0=[C.rest(K,cor,w1) for K in (N-2,N-1,N)]; memo={}
        X=[(lambda b,i=i:memo.setdefault((i,str(b)),X0[i](arb(b)))) for i in range(3)]; st=[((U1,U2,w1,w2),0)]; n=0; g=I; worst=0; ok=True
        while st and ok:
            (a1,a2,y1,y2),dep=st.pop(); x=C.data(arb(b),X,(a1,a2,y1,y2)); h=closes(N,x,b) if x and max(float(y.upper()) for y in x)<.06 else None
            if h is not None and h>=GMIN: top5=[amax([p,q]) for p,q in zip(top5,x)]; n+=1; g=min(g,h); worst=max(worst,max(float(y.upper()) for y in x)); continue
            if dep>=16 or max(a2,-a1,y2)==I: ok=False; break
            if (a2-a1)/6>(y2-y1): m=(a1+a2)/2; st+=[((a1,m,y1,y2),dep+1),((m,a2,y1,y2),dep+1)]
            else: m=(y1+y2)/2; st+=[((a1,a2,y1,m),dep+1),((a1,a2,m,y2),dep+1)]
        od=None
        if ok: C.small.X6c=X[0](b) if N<=8 else C.small.rest(6,cor,w1)(arb(b)); od=order(C,N,b,top5,(U1,U2,w1,w2),ORD)
        bad+=not ok; out.write(key+' | %s N %d fine %d gap %.4f largest %.2e order %s s %.1f\n'%('OK' if ok else 'FAIL',N,n,g,worst,'%.4f'%od if od else 'none',time.time()-t1)); out.flush()
    print('lines',len(L),'failed',bad,'s',round(time.time()-t0,1),'peak MB',round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform=='darwin' else 10)))
