# Second program, independent of check.cpp: spectra of all momentum blocks (LAPACK) with a rigorous residual bound, intervals of mpmath, exact fractions
# for the moment problem. Same rules as in the paper, even rings. usage: spectra.py D|O n b lo hi cells [g]
import numpy as np,sys,math
from fractions import Fraction as Fr
from mpmath import iv,mp,mpf
iv.prec=110; mp.prec=110
mode,n,b,lo,hi,nc=sys.argv[1],int(sys.argv[2]),float(sys.argv[3]),float(sys.argv[4]),float(sys.argv[5]),int(sys.argv[6]); geo=len(sys.argv)>7
D=sorted({round((lo*(hi/lo)**(i/nc) if geo else lo+(hi-lo)*i/nc)*16384)/16384 for i in range(nc+1)}); I=iv.mpf
def blocks(N):
    words=[w for w in range(2**N) if not w&(w>>1) and not (w&1 and w>>(N-1))] if N<=12 else None
    if words is None:
        cur=[(0,0),(1,1)]                                   # (word, first digit); digit by digit
        for i in range(1,N): cur=[(w,a) for w,a in cur]+[(w|1<<i,a) for w,a in cur if not w>>(i-1)&1]
        words=[w for w,a in cur if not (a and w>>(N-1)&1)]
    ix={w:i for i,w in enumerate(words)}; cls=[-1]*len(words); pos=[0]*len(words); orb=[]
    for i,w in enumerate(words):
        if cls[i]>=0: continue
        x=w; k=0
        while cls[ix[x]]<0: cls[ix[x]]=len(orb); pos[ix[x]]=k; x=(x>>1)|((x&1)<<(N-1)); k+=1       # shift to the right
        orb.append((w,k))
    M=[]
    for q in range(N//2+1):
        keep=[a for a,(w,k) in enumerate(orb) if q*k%N==0]; at={a:i for i,a in enumerate(keep)}; A=np.zeros((len(keep),)*2,complex)
        for a in keep:
            w,k=orb[a]
            for s in range(N):
                if w>>((s+1)%N)&1 or w>>((s-1)%N)&1: continue
                j=ix[w^(1<<s)]
                if cls[j] in at: A[at[cls[j]],at[a]]+=.5*math.sqrt(k/orb[cls[j]][1])*np.exp(-2j*math.pi*((q*pos[j])%N)/N)
        cn=np.array([bin(orb[a][0]).count('1') for a in keep],float); mult=2 if 0<q<N/2 else 1
        if mult==1: A=A.real
        M.append((A,cn,mult))
    assert sum(len(c)*m for _,c,m in M)==len(words); return M
S={}
def spectrum(N):
    for A,cn,mult in blocks(N):
        for d in D:
            H=A-np.diag(d*cn); w,v=np.linalg.eigh(H); m=len(w); nh=np.linalg.norm(H)+1; u=2.3e-16
            R=np.linalg.norm(H@v-v*w)+8*m*u*nh*math.sqrt(m); O=np.linalg.norm(v.conj().T@v-np.eye(m))+8*m*u*m
            e=R+2*nh*O+1e-14*nh; x=(np.abs(v)**2*cn[:,None]).sum(0)*1.; S.setdefault((N,d),[]).append((w,x,mult,e,O))
for N in sorted({k for k in (n-10,n-8,n-6,n-4,n-2,n,n+1) if k>=3}): spectrum(N)
mem={}
def LZ(N,d,bb):
    """(log Z, d log Z/d De) as intervals. |eigenvalue error| <= e (Weyl); the density changes by at most (N/2)(exp(2 b e)-1) + 2 N O"""
    if (N,d,bb) in mem: return mem[N,d,bb]
    w=np.concatenate([np.repeat(t[0],t[2]) for t in S[N,d]]); x=np.concatenate([np.repeat(t[1],t[2]) for t in S[N,d]]); e=max(t[3] for t in S[N,d]); O=max(t[4] for t in S[N,d])
    m=w.min(); p=np.exp(-bb*(w-m)); z=float(p.sum()); r=bb*e+1e-11; dn=N*(math.exp(2*bb*e)-1)+2*N*O+1e-10*N; rho=float((p*x).sum())/z
    L=-I(bb)*I(float(m))+iv.log(I(z)); mem[N,d,bb]=(L+I([-r,r]),I(bb)*(I(rho)+I([-dn,dn]))); return mem[N,d,bb]
up=lambda x:I(x.b); dn=lambda x:I(x.a)
def big(l): return I(max(x.b for x in l))
class No(Exception): pass
def ok(c):
    if c is not True: raise No
def hermite(t,m):       # exact coefficients c_i, sum c_i x^i <= x^m for x >= 0, contact of order 2 at the points t
    k=2*len(t); A=[];
    for x in t: A.append([x**i for i in range(k)]+[x**m]); A.append([i*x**(i-1) if i else Fr(0) for i in range(k)]+[m*x**(m-1)])
    for i in range(k):
        q=next(j for j in range(i,k) if A[j][i]!=0); A[i],A[q]=A[q],A[i]; A[i]=[y/A[i][i] for y in A[i]]
        for j in range(k):
            if j!=i and A[j][i]!=0: A[j]=[y-A[j][i]*z for y,z in zip(A[j],A[i])]
    return [A[i][k] for i in range(k)]
class C:
    def __init__(s,i): s.a,s.c=D[i],D[i+1]; s.h=I(s.c)-I(s.a); s.t={}; s.k={}
    def tilt(s,bb):
        if bb not in s.t: s.t[bb]=I(float(mpf(((LZ(n,s.c,bb)[0]-LZ(n,s.a,bb)[0])/(s.h*n)).mid)))
        return s.t[bb]
    def U(s,N,bb,x): p,q=LZ(N,s.a,bb)[0],LZ(N,s.c,bb)[0]; return up(p*(1-x/s.h)*1+q*x/s.h-N*s.tilt(bb)*x) if False else up(p+x*((q-p)/s.h-N*s.tilt(bb)))
    def W(s,N,bb,x):
        (p,dp),(q,dq)=LZ(N,s.a,bb),LZ(N,s.c,bb); g=N*s.tilt(bb); A=dn(p+x*(dp-g)); B=dn(q-dq*(s.h-x)-g*x); return A if A.a>B.a else B
    def coef(s,bb,r):
        if (bb,r) in s.k: return s.k[bb,r]
        l=[mpf(LZ(n-4*r+2+2*i,s.a,bb)[0].mid) for i in range(2*r)]; y0=Fr(float(mp.exp(l[-1]-l[-2]))); res=None
        m=[mp.exp(l[i]-l[-1])*mpf(y0.numerator)**(2*r-1-i)/mpf(y0.denominator)**(2*r-1-i) for i in range(2*r)]
        try:
            q=mp.lu_solve(mp.matrix(r,r)+mp.matrix([[m[i+j] for j in range(r)] for i in range(r)]),mp.matrix([-m[i+r] for i in range(r)])); z=[mp.re(y) for y in mp.polyroots([mpf(1)]+[q[r-1-i] for i in range(r)],maxsteps=400,extraprec=300)]
            if min(z)>1e-6:
                t=[Fr(round(float(y)*2**40),2**40) for y in z]; M=n//2+2*r-1; h=hermite(t,M); res=[h[i]*y0**(M-i) for i in range(2*r)]
        except (ZeroDivisionError,ValueError,StopIteration,mp.NoConvergence): res=None
        s.k[bb,r]=res; return res
    def two(s,bb,x):     # lower bound of log Z_2n
        best=dn((1+I(n)/2)*s.W(n,bb,x)-I(n)/2*s.U(n-2,bb,x))
        for r in (2,3):
            if (n-4*r+2,s.a) not in S: continue
            h=s.coef(bb,r)
            if h is None: continue
            v=I(0)
            for i,q in enumerate(h): N=n-4*r+2+2*i; v+=I(q.numerator)/I(q.denominator)*iv.exp(s.W(N,bb,x) if q>0 else s.U(N,bb,x))
            if v.a>0 and iv.log(dn(v)).a>best.a: best=dn(iv.log(dn(v)))
        return best
    def V(s,x): e=up(iv.exp(s.U(n+1,b,x)-I(1.5)*s.W(n,b,x)+s.U(n-2,b,x)/2)); return up((1+e)/2),e
F=lambda u:up(u**2/(2*(1-u)**2))
P12=[I([j/12,(j+1)/12]) for j in range(12)]
def one(c):
    ps=[];qs=[]
    for y in P12:
        x=y*c.h; v,_=c.V(x); v=v if v.b<1 else I(1); u=c.U(n,b,x); g=(c.tilt(2*b)-2*c.tilt(b))*2*n*x; ps.append(1-iv.exp(c.two(b,x)-2*u)); qs.append(1-iv.exp(c.two(2*b,x)+g-4*u)/(v**2+(1-v)**2)**2)
    p,q=big(ps+[I(0)]),big(qs+[I(0)]); p0,q0=p,q; g=None
    for j in range(60):
        ok(p<.5);ok(q<.5); z=up(1-(1-q)*(1-p)**2); ok(z<.5); p1=F(z); z=up(1-(1-p1)*(1-q)**2); ok(z<.5); q1=F(z)
        r,r1=p/(1-p),p1/(1-p1); T=((1-q)/(1+r1)/(1+r*r))**2; ok(T>.5); y=iv.sqrt(2*dn(T)-1); w=dn(iv.log((1+y)/(1-y))/(I(b)*2**j)); g=w if g is None or w.a<g.a else g
        if p.b<1e-9 and q.b<1e-9:
            m=big([p,q,I(10)**-60]); w=dn(iv.log(1/(5*m)-1)/(I(b)*2**j)); g=w if w.a<g.a else g; return g,2*n,(p0,q0)
        p,q=p1,q1
    raise No
def sq(a,c,G=None):
    G=big([a-c if G is None else G,I(0)]); ok(G<.25); ok(a+2*G<3); s=up(G/(1-2*G)); y=dn(c-s*s-1); ok(y>0); return s,dn(iv.sqrt(dn((c-s*s)/2))),dn(iv.sqrt(y))
def rest(v,e,t):
    v=big([v,I(0)]);e=big([e,I(0)]); ok(v<.04); ok(t<.55); r=I(.4)
    for _ in range(50):
        x=up((v*(1-r)+e*t*t/(1-r))/(1-r-t)); r=x if x.b<r.b else r
    for _ in range(50): x=up((v+3*r**2+(e*t**2+2*t*r**2)/(1-r)**2)/2); r=x if x.b<r.b else r      # Lemma 3'
    return r
def pw(x,y): return up(iv.exp(y*iv.log(x))) if x.b>0 and x.a>0 else I(0)
def nxt(N,u,d,e1,e2,v,B):
    nu=2+I(1)/N; c1=1-d; A=1+e1; S2=dn((1-v)*(1+c1**2)**2/2)
    def width(E,y,k,m,low):      # largest value of E(2-del+y)^2/2 - (k/2)(1+(1-del)^2)^2 on 0 <= del <= m; low = lower bound of the second term at m
        if (2*k*(1-m)*(1+(1-m)**2)).a>=(E*(2+y)).b: return up(E*(2-m+y)**2/2-low)
        return up(E*(2+y)**2/2-low)
    s,x0,x1=sq(up(A*(2+u)**2/2),S2,width(A,u,1-v,d,S2)); sn=pw(s,nu); o=up(1-dn(iv.exp(nu*iv.log(c1)))+pw(u,nu)); t0=dn(iv.exp(nu*iv.log(x0))); ok(t0+dn(iv.exp(nu*iv.log(x1)))-sn>o*o)
    X=dn(1-(sn+o*o)/t0); ok(X>0); R=dn(iv.exp(2/nu*iv.log(X))); d1=big([1-R,I(0)]); u1=up((s/x0)**2); m=up(1-iv.sqrt(1-d1)); y=up(s/x0)
    def sec(v,e,t): r=rest(v,e,t); q=up(2*r*r/(1-big([v,I(0)]))); ok(q<.3); return r,q
    t1=up((2+s*s)/(1+c1**2)**2); t2=dn(1-((1+v)/(1-v))**2/2); ok(t2>0)
    for _ in range(4):
        low=dn(t2*(2-d1)**2); z,_,_=sq(up((1+e2)*(2+y)**2/2),low,width(1+e2,y,2*t2,m,low)); f1=big([2*(2+z*z)/(2-d1)**2-1,I(0)]); r,q=sec(v,f1,t1); w=dn((1-q)**2/2); t2=w if w.a>t2.a else t2
    DD=up(f1+1-(1-q)**2); f2=up(4*DD/(1-q)**2+8*q**4/(1-q)**4)
    w=up(1-(S2-s*s)**2/(2+u**4)**2); r4,q4=sec(w,2*(2+z**4)/(1+(1-d1)**2)**2-1,up((2+s**4)/(1+c1**4)**2)); v1=big([1-(1-q4)**2,I(0)]); st=None
    try:            # rings with 2N to 8N atoms at B
        w=up(1-((S2-s*s)/2)**4/(1+u*u/2)**2); e5=big([2*(2+z*z)/(1+(1-d1)**4)**2-1,I(0)]); r5,q5=sec(w,e5,up((2+s*s)/(1+c1**8)**2)); w0=dn((1-w)/2); ok(r5<w0); Dm=up(iv.sqrt(up(e5+1-(1-q5)**2))); y=up(Dm/(1-q5)); ok(y<.5); st=(dn(iv.log(w0/r5)/B),up(iv.log((1+y)/(1-y))/(2*B)))
    except No: pass
    return (2*N,u1,d1,f1,f2,v1,2*B),st
def twolev(c):
    L=[]
    for y in P12:
        x=y*c.h; V,e=c.V(x); u0=c.U(n,b,x); w0=c.W(n,b,x); g=(c.tilt(2*b)-2*c.tilt(b))*n*x; g2=(c.tilt(b)-2*c.tilt(b/2))*n*x; P=dn(iv.exp(c.two(b,x)-2*u0)); ok(P>.25);ok(P<V);ok(V<1)
        H=lambda y:(1-P-2*y*(1-y))/(1-y); rs=big([H(P),H(V)]); u=up(rs/P); ok(V+u<1); d=up(1-(P-V*V)/(1-V)/V); e1=big([2*iv.exp(c.U(n,2*b,x)+g-2*w0)-1,I(0)]); v=1-8*iv.exp(c.two(2*b,x)+2*g-4*u0)/(1+e*e)**2
        vh=up(1-2*iv.exp(w0+g2-2*c.U(n,b/2,x))); th=up(iv.exp(u0+g2-2*c.W(n,b/2,x))); r=rest(vh,e1,th); q=up(2*r*r/(1-big([vh,I(0)]))); ok(q<.3); DD=up(e1+1-(1-q)**2); L.append((u,d,e1,up(4*DD/(1-q)**2+8*q**4/(1-q)**4),v))
    x=(n,)+tuple(big([l[k] for l in L]+[I(0)]) for k in range(5))+(I(b),); x0=x; st=[]
    while True:
        y,s=nxt(*x); st.append(s); x=y
        if all(t.b<1e-9 for t in x[1:6]): break
        ok(len(st)<40)
    m=big(list(x[1:6])+[I(10)**-60]); g=dn(iv.log(1/(2400*m))/x[6]); j0=next((i for i in range(len(st)) if all(t is not None for t in st[i:])),len(st))
    for t in st[j0:]: g=t[0] if t[0].a<g.a else g
    return g,2*n*2**j0,x0[1:6]
bad=0;g=None;N0=0;w=None
for i in range(len(D)-1):
    try:
        y=(one if mode=='D' else twolev)(C(i)); g=y[0] if g is None or y[0].a<g.a else g; N0=max(N0,y[1]); w=y[2] if w is None else [big([a,c]) for a,c in zip(w,y[2])]
    except No: bad+=1
print('RESULT second program %s n=%d b=%g De [%.5f,%.5f] cells %d not closed %d'%(mode,n,b,D[0],D[-1],len(D)-1,bad),'' if g is None else 'gap >= %.5f for even N >= %d data <= '%(float(mpf(g.a)),N0)+' '.join('%.2e'%float(mpf(x.b)) for x in w),'CLOSED' if not bad else 'OPEN')
