# Program 2 for Proposition 5.1: the same inequality F > 0, written separately: one projective chart t_j = c_j/(1+c_j), polynomials assembled by
# exact rational dictionaries from the definitions of f, X and h, numpy interval arithmetic, all boxes of one generation together
# usage: python3 inequality_2.py BETA a b mu     (BETA as a fraction, the others as integers in units of 1e-6)
import sys, numpy as np
from fractions import Fraction as Q
from math import factorial
BETA=Q(sys.argv[1]); a,b0,mu=[Q(int(v),10**6) for v in sys.argv[2:5]]
# ---- polynomials in c1,c2,c3 and v=u^2 : dict (i,j,k,l)->Fraction
class P(dict):
    def __add__(s,o):
        r=P(s); o=o if isinstance(o,P) else K(o)
        for k,v in o.items(): r[k]=r.get(k,0)+v
        return r
    __radd__=__add__
    def __mul__(s,o):
        o=o if isinstance(o,P) else K(o); r=P()
        for k,v in s.items():
            for m,w in o.items(): q=tuple(x+y for x,y in zip(k,m)); r[q]=r.get(q,0)+v*w
        return r
    __rmul__=__mul__
    def __sub__(s,o): return s+(-1)*(o if isinstance(o,P) else K(o))
    def __rsub__(s,o): return (-1)*s+o
def K(x): return P({(0,0,0,0):Q(x)})
c=[P({tuple(int(i==j) for i in range(4)):Q(1)}) for j in range(3)]; v=P({(0,0,0,1):Q(1)}); b=K(b0)+mu*(v-6)
hat=[c[1]*c[2],c[0]*c[2],c[0]*c[1]]; e1=sum((x*x for x in c),K(0)); e2=sum((x*x for x in hat),K(0)); s1=sum(c,K(0)); s2=sum(hat,K(0)); s3=c[0]*c[1]*c[2]; e3=s3*s3
w1=s1*s1-Q(1,3)*e1; w2=s2*s2-Q(1,3)*e2
def pieces(y):
    f=1+Q(1,3)*e1+Q(1,3)*e2+e3+2*y*s3; X=e1+Q(4,3)*e2+3*e3; h=Q(1,3)*e1+Q(2,3)*e2+3*e3+3*y*s3
    A0=X-a*h+b*f; Z=K(0); qs=K(0); De2=K(0)
    for j in range(3):
        o=e1-c[j]*c[j]                                      # coefficient of Re W_jj, term by term
        z=c[j]*(2*b-a)+y*hat[j]*(2*b-2*a)+Q(1,2)*c[j]*o*(2*b-3*a)+y*c[j]*s3*(2*b-4*a)+hat[j]*s3*(2*b-5*a)   # f and h: e1, e2, e1 e2*, e1 d*, e2 d*
        z=z+2*c[j]*o+2*y*c[j]*s3+4*hat[j]*s3                 # X: De1.De2, De1.De3, De2.De3
        Z=Z+z*z; qs=qs+2*(c[j]+hat[j]+Q(1,2)*c[j]*o+c[j]*s3+hat[j]*s3)
        sj=s1-c[j]; De2=De2+c[j]*c[j]*(sj*sj-Q(1,3)*o)
    return f,A0,Z,qs,De2+Q(4,3)*e2
Q6=3*s3+Q(1,2)*sum((c[i]*hat[k] for i in range(3) for k in range(3) if i!=k),K(0))
# ---- intervals with gradient, arrays of boxes; variables t1,t2,t3,u
EPS=2.3e-16
class I:
    def __init__(s,l,h): s.l,s.h=l,h
def wid(l,h): return I(l-np.abs(l)*EPS-1e-300,h+np.abs(h)*EPS+1e-300)
def add(x,y): return wid(x.l+y.l,x.h+y.h)
def mul(x,y):
    p,q,r,s=x.l*y.l,x.l*y.h,x.h*y.l,x.h*y.h; return wid(np.minimum(np.minimum(p,q),np.minimum(r,s)),np.maximum(np.maximum(p,q),np.maximum(r,s)))
def con(q): f=float(q); return I(np.float64(f-abs(f)*EPS-1e-300),np.float64(f+abs(f)*EPS+1e-300))
def neg(x): return I(-x.h,-x.l)
class G:
    def __init__(s,v,g): s.v,s.g=v,g
    def __add__(s,o): return G(add(s.v,o.v),[add(x,y) for x,y in zip(s.g,o.g)])
    def __sub__(s,o): return s+G(neg(o.v),[neg(x) for x in o.g])
    def __mul__(s,o): return G(mul(s.v,o.v),[add(mul(x,o.v),mul(s.v,y)) for x,y in zip(s.g,o.g)])
    def sc(s,q): k=q if isinstance(q,I) else con(q); return G(mul(s.v,k),[mul(x,k) for x in s.g])
def evalpoly(p,mon):
    vv=I(0.,0.); g=[I(0.,0.) for _ in range(4)]
    for (i,j,k,l),co in p.items():
        if co==0: continue
        k0=con(co); A=[mon[0][i],mon[1][j],mon[2][k],mon[3][l]]; p01=mul(A[0][0],A[1][0]); p23=mul(A[2][0],A[3][0])
        vv=add(vv,mul(k0,mul(p01,p23)))
        g[0]=add(g[0],mul(k0,mul(mul(A[0][1],A[1][0]),p23))); g[1]=add(g[1],mul(k0,mul(mul(A[0][0],A[1][1]),p23)))
        g[2]=add(g[2],mul(k0,mul(p01,mul(A[2][1],A[3][0])))); g[3]=add(g[3],mul(k0,mul(p01,mul(A[2][0],A[3][1]))))
    return G(vv,g)
def pw(x,n):
    r=I(np.ones_like(x.l),np.ones_like(x.l))
    for _ in range(n): r=mul(r,x)
    return r
def monos(t,u,deg=2):
    out=[]
    if deg==4: # Z has degree 4 in each c_j: c^i -> t^i (1-t)^(4-i)
        for x in t:
            w=wid(1-x.h,1-x.l); xp=[pw(x,n) for n in range(5)]; wp=[pw(w,n) for n in range(5)]; L=[]
            for i in range(5):
                d=I(0.*x.l,0.*x.l)
                if i>0: d=add(d,mul(con(i),mul(xp[i-1],wp[4-i])))
                if i<4: d=add(d,neg(mul(con(4-i),mul(xp[i],wp[3-i]))))
                L.append((mul(xp[i],wp[4-i]),d))
            out.append(L)
    for x in (t if deg==2 else []): # c^i -> t^i (1-t)^(2-i) and derivative
        w=wid(1-x.h,1-x.l); m2=con(-2); two=con(2)
        out.append([(mul(w,w),mul(m2,w)),(mul(x,w),add(w,neg(x))),(mul(x,x),mul(two,x))])
    us=[pw(u,n) for n in range(5)]; out.append([(us[0],I(0.*u.l,0.*u.l)),(us[2],mul(con(2),u)),(us[4],mul(con(4),us[3]))]); return out
rep=[{(0,0):1}]
for _ in range(30):
    d={}
    for (p,q),m in rep[-1].items():
        for x in ((p+1,q),(p-1,q+1),(p,q-1),(q*0+p,q+1),(p+1,q-1),(p-1,q)):
            if min(x)>=0: d[x]=d.get(x,0)+m
    rep.append(d)
def series(r,x,n0): # x: G or constant interval
    dm=(r[0]+1)*(r[1]+1)*(r[0]+r[1]+2)//2; V=I(0.,1e-13); D=I(0.,1e-12); p=[pw(x.v,0)]
    for n in range(1,31): p.append(mul(p[-1],x.v))
    for n in range(n0,31):
        m=rep[n].get(r,0)
        if m: V=add(V,mul(con(Q(m,dm*factorial(n))),p[n])); D=add(D,mul(con(Q(m*n,dm*factorial(n))),p[n-1])) if n else D
    return G(V,[mul(D,y) for y in x.g])
R3=I(np.float64(1.7320508075688772),np.float64(1.7320508075688774)); PC={y:pieces(y) for y in (1,-1)}; hf=Q(1,2)
CP={y:dict(main=PC[y][1]-mu*Q(10,6)*PC[y][3],Z=3*PC[y][2],f=PC[y][0],q=PC[y][3],D=PC[y][4],adj1=(a-b)*e1,adj1w=(a-b)*w1,adj2=(2*a-b)*e2,adj2w=(2*a-b)*w2,six=(3*a-2*b)*Q6,ww=w1+w2,q6=Q6) for y in (1,-1)}
def F(t,u,y,lam,hi):
    z=I(0.*u.l,0.*u.l); one=I(z.l+1,z.l+1); mon=monos(t,u); mon4=monos(t,u,4); E={k:evalpoly(p,mon4 if k=='Z' else mon) for k,p in CP[y].items()}
    x=G(mul(u,con(BETA/6)),[z,z,z,add(z,con(BETA/6))]); s=G(add(z,con(BETA)),[z]*4) if hi else x.sc(R3)
    n3=series((1,0),x,0); n8=series((1,1),s,2); n83=series((1,1),s,3); n6=series((2,0),s,0); n15=series((2,1),s,0); n10=series((3,0),s,0); no=series((1,0),s,0) if hi else n3.sc(R3)
    x2=x*x; Il=G(add(one,z),[z]*4)+x2-(x2*x).sc(Q(1,3)); L=G(I(lam,lam),[z]*4); Li=I(1/lam*(1-EPS),1/lam*(1+EPS)); m=10*mu
    r=Il*E['main']-((E['Z'].sc(Li)+L)*n3).sc(hf)-(E['f']*n3).sc(3*m)-x2.sc(Q(3,8))*(E['adj1']+E['adj2'])-(E['adj1w']+E['adj2w'])*n83-E['D']*n8-E['six']*n6
    r=r-(E['q']*(n8.sc(Q(8,3))+no+n6.sc(2))).sc(m*hf)-(E['ww']*(no.sc(3)+n6.sc(6)+n15.sc(15))).sc(m/8)-(E['q6']*(n8.sc(8)+n10.sc(10)+no.sc(3)+n15.sc(15))).sc(m/6)
    return r,E['Z']
def test(lo,hi_,big): # arrays (4,n); returns bool, split index
    n=lo.shape[1]; good=np.zeros(n,bool); box=[I(lo[i],hi_[i]) for i in range(4)]; mid=[I(.5*(lo[i]+hi_[i]),.5*(lo[i]+hi_[i])) for i in range(4)]
    zz=[F(mid[:3],mid[3],y,np.ones(n),big)[1].v.h for y in (1,-1)]; sp=None
    for w in (1.,.75,.5):
        lam=np.sqrt(np.maximum(w*zz[0]+(1-w)*zz[1],1e-7)); allg=np.ones(n,bool); s=0
        for y in (1,-1):
            r,_=F(box[:3],box[3],y,lam,big); C=[]
            for i in range(4): C.append(np.where(r.g[i].l>=0,lo[i],np.where(r.g[i].h<=0,hi_[i],mid[i].l)))
            C=[I(x,x) for x in C]; f,_=F(C[:3],C[3],y,lam,big)
            tot=f.v
            for i in range(4):
                k=mul(r.g[i],wid(lo[i]-C[i].l,hi_[i]-C[i].l)); mono=(r.g[i].l>=0)|(r.g[i].h<=0); tot=add(tot,I(np.where(mono,np.maximum(k.l,0),k.l),k.h))
            allg&=(tot.l>0)|(r.v.l>0); s=s+np.array([(hi_[i]-lo[i])*(np.maximum(abs(r.g[i].l),abs(r.g[i].h))+1e-3) for i in range(4)])
        good|=allg; sp=s if sp is None else sp
    return good,np.argmax(sp,axis=0)
total=0
for big,(u0,u1) in ((False,(0.,3.4641)),(True,(3.4641,6.))):
    lo=np.array([[0.],[0.],[0.],[u0]]); hi=np.array([[1.],[1.],[1.],[u1]]); it=0
    while lo.shape[1]:
        L2=[];H2=[]; it+=1
        for q in range(0,lo.shape[1],4000):
            l,h=lo[:,q:q+4000],hi[:,q:q+4000]; g,k=test(l,h,big); total+=len(g); l,h,k=l[:,~g],h[:,~g],k[~g]; j=np.arange(len(k)); m=.5*(l[k,j]+h[k,j]); h1=h.copy(); h1[k,j]=m; l1=l.copy(); l1[k,j]=m; L2+=[l,l1]; H2+=[h1,h]
        lo=np.concatenate(L2,1); hi=np.concatenate(H2,1); keep=(hi[0]>=lo[1])&(hi[1]>=lo[2]); lo,hi=lo[:,keep],hi[:,keep]
        if it%8==0: print(big,it,lo.shape[1],total,flush=True)
        if total>4e6: print("RESULT box limit, not certified"); sys.exit(1)
print("RESULT second program: F>0 certified, beta=%s a=%s b=%s mu=%s boxes %d"%(BETA,a,b0,mu,total))
