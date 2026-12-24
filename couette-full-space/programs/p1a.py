"""PROGRAM 1, matrix elements. Plane Couette flow, box 2pi/alpha, 2pi/gamma with alpha = 1, gamma = 7/4 (exact doubles). Perturbations in ONE of the four symmetry classes cl = (sign under the shift-reflection, sign under the inversion);
the flow itself is in the class S0 = (1,1). Every number is a double; every computed array has a companion with the same formula in absolute values. Lemma: an expression with +,-,* and at most n roundings
on every path has an error at most gamma(n)*(the expression with absolute values), gamma(n)=nu/(1-nu), u=2^-53. Tables: Arb, rounded to nearest. DEPTH=4000 roundings are allowed per entry."""
import numpy as np, scipy.linalg as sl, sys, time, os, resource, json, math
from flint import arb, ctx, fmpq
from scipy.linalg.blas import dgemm,dtrsm
ctx.prec=300; u=2.**-53; gam=lambda n:n*u/(1-n*u); DEPTH=4000; UP=1+1e-6
def pr(*a): print(*a,flush=True)
def mem(lim=float(os.environ.get('LIM','300'))):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>lim: pr('RESULT STOP memory %.0f MB'%m); os._exit(3)
    return m
T0=time.time(); al,ga=1.0,1.75; S0=(1,1); NAMES={"SSS":(1,1),"AAS":(-1,1),"ASA":(-1,-1),"SAA":(1,-1)}
def rd(x):          # nearest double of an Arb number, relative accuracy checked
    if not (x.rel_accuracy_bits()>=70): raise ValueError('table entry not accurate')
    return float(x.mid())
def nodes(Q):
    assert Q%2==0      # no node at y=0
    return [arb.legendre_p_root(Q,k,weight=True) for k in range(Q)]
def tables(J,Q):
    """T[profile,m,q]: phi,phi',phi'' (j=m+2), psi,psi' (j=m+1) at the Gauss nodes; weights"""
    yw=nodes(Q); T=np.zeros((5,J,Q)); y=np.zeros(Q);w=np.zeros(Q); sq=[(arb(2*j+1)/2).sqrt() for j in range(J+3)]
    for q,(yy,ww) in enumerate(yw):
        P=[arb(1),yy]
        for j in range(1,J+4): P.append(((2*j+1)*yy*P[j]-j*P[j-1])/(j+1))
        y[q]=rd(yy) if abs(float(yy.mid()))>1e-30 else 0.; w[q]=rd(ww)
        for m in range(J):
            j=m+1; T[4,m,q]=rd(sq[j]*P[j]); T[3,m,q]=rd(sq[j]*(P[j+1]-P[j-1])/(2*j+1))
            j=m+2; T[2,m,q]=rd(sq[j]*P[j]); T[1,m,q]=rd(sq[j]*(P[j+1]-P[j-1])/(2*j+1)); T[0,m,q]=rd(sq[j]/(2*j+1)*((P[j+2]-P[j])/(2*j+3)-(P[j]-P[j-2])/(2*j-1)))
    return y,w,T
def tcv(kind,m,s): return 1.0*(kind=='c') if m==0 else (.5 if kind=='c' else s/(2j))
def coef(ty,l,n,par,s,t,cl):
    """factor of e^{i(s l x + t n z)} in the potential of a basis function; class (1,1) as in the existence proof; sign -1 under the shift-reflection turns cos z <-> sin z, and the x-type follows from the inversion"""
    fz=cl[0]<0;fx=(cl[0]<0)!=(cl[1]<0);sh=(l+n)%2;X=(par==1)==(sh==0);Z=(sh==0)==(ty==0);X=X!=fx;Z=Z!=fz      # True = cos
    return tcv('c' if X else 's',l,s)*tcv('c' if Z else 's',n,t)
def alist(ty,l,n,J,par,cl):
    if l+n==0: return np.arange(par,J,2) if (ty and par==(1 if cl[1]>0 else 0)) else np.zeros(0,int)      # mean flow: u in the classes S.., w in A..
    return np.arange(par,J,2) if coef(ty,l,n,par,1,1,cl)!=0 else np.zeros(0,int)
KEYS=((0,0),(0,1),(1,0),(1,1)); mult=lambda l,n:(1+(l>0))*(1+(n>0)); ksq=lambda l,n:(al*l)**2+(ga*n)**2
def bound(ty,j,k2):  # |v|^2 >= bound ||v||^2 for fields of one mode with indices >= j only
    if ty: return k2+j*(j+1.)
    return max(k2+(j*(j+1.)+k2)/(1+k2/(j*(j-1.))),k2+2.467)
# ---------- coefficient sets: dict (ty,l,n,par)->(m,x) ----------
def split(C): return {(ty,l,n,p):(m[m%2==p],x[m%2==p]) for (ty,l,n),(m,x) in C.items() for p in (0,1) if (m%2==p).any()}
def group(idx,x):
    C={}
    for (ty,l,n,j),v in zip(idx.tolist(),x.tolist()): C.setdefault((ty,l,n,(j-2+ty)%2),[]).append((j-2+ty,v))
    return {k:(np.array([m for m,_ in sorted(v)],int),np.array([t for _,t in sorted(v)])) for k,v in C.items()}
def loadsol(f):
    d=np.load(f);assert d['p'][0]==al and d['p'][1]==ga;C=group(d['idx'],d['x'])
    for (ty,l,n,p),(m,_) in C.items(): assert np.isin(m,alist(ty,l,n,int(m.max())+1,p,S0)).all()
    return float(d['p'][2]),C
def trunc(C,L,N,J,p=3):
    lo,hi={},{}
    for (ty,l,n,q),(m,x) in C.items():
        k=(l/(L+.5))**p+(n/(N+.5))**p+((m+2-ty)/(J+.5))**p<=1
        if k.any(): lo[(ty,l,n,q)]=(m[k],x[k])
        if (~k).any(): hi[(ty,l,n,q)]=(m[~k],x[~k])
    return lo,hi
dims=lambda C:(max(k[1] for k in C),max(k[2] for k in C),max(int(v[0].max())+2-k[0] for k,v in C.items()))
def fourier(C,T,y,ab,cl=S0):
    """F[p+L,q+N,i,Q] and d/dy; y given: laminar flow added. ab: absolute values everywhere"""
    L,N,_=dims(C);Q=T.shape[2];F=np.zeros((2*L+1,2*N+1,3,Q),float if ab else complex);D=np.zeros_like(F);A=np.abs if ab else (lambda z:z); TT=A(T)
    for (ty,l,n,par),(m,x) in C.items():
        g=[A(x)@TT[3*ty+i][m] for i in range(3-ty)]; k2=ksq(l,n);k=math.sqrt(k2)
        for s in ((1,-1) if l else (1,)):
            for t in ((1,-1) if n else (1,)):
                a,b=al*s*l,ga*t*n
                if k2==0: mc=0 if cl[0]>0 else 2;F[L,N,mc]+=g[0];D[L,N,mc]+=g[1];continue
                cc=coef(ty,l,n,par,s,t,cl);f=F[L+s*l,N+t*n];d=D[L+s*l,N+t*n]
                if ty==0:
                    ex,ez,cy=A(1j*a/k2*cc),A(1j*b/k2*cc),A(cc); f[0]+=ex*g[1];f[1]+=cy*g[0];f[2]+=ez*g[1];d[0]+=ex*g[2];d[1]+=cy*g[1];d[2]+=ez*g[2]
                else: cx,cz=A(1j*b/k*cc),A(-1j*a/k*cc);f[0]+=cx*g[0];f[2]+=cz*g[0];d[0]+=cx*g[1];d[2]+=cz*g[1]
    if y is not None: F[L,N,0]+=A(y);D[L,N,0]+=1
    return F,D
def bandgram(ty,a,l,n):
    """Gram matrix of |.| for the indices a (one parity, step 2); closed formulas, every entry a sum of terms of one sign"""
    j=a+2.-ty;z=len(a);i=np.arange(z);k2=ksq(l,n);mu=1./mult(l,n);c=np.sqrt(j+.5)/(2*j+1);P=np.zeros((z,z)); P[i,i]=c*c*(2/(2*j+3)+2/(2*j-1));o=-c[:-1]*c[1:]*2/(2*j[:-1]+3);P[i[:-1],i[1:]]=o;P[i[1:],i[:-1]]=o
    if ty: return mu*(np.eye(z)+k2*P)
    c1=c/(2*j+3);c0=-c*(1/(2*j+3)+1/(2*j-1));cm=c/(2*j-1);h=lambda i:2/(2*i+1);F=np.zeros((z,z));F[i,i]=c1**2*h(j+2)+c0**2*h(j)+cm**2*h(j-2)
    o=c1[:-1]*c0[1:]*h(j[:-1]+2)+c0[:-1]*cm[1:]*h(j[:-1]);F[i[:-1],i[1:]]=o;F[i[1:],i[:-1]]=o
    if z>2: o=c1[:-2]*cm[2:]*h(j[:-2]+2);F[i[:-2],i[2:]]=o;F[i[2:],i[:-2]]=o
    return mu*(np.eye(z)/k2+2*P+k2*F)
class TailForm:
    """lower bound of Q=(1-kap)G-Re M_s on the span of all indices from a list on; returns U with U Q' U^T close to 1 and eps>=||UQ'U^T-1||"""
    def __init__(S,Re,kap,sc,smax,J):
        S.Re,S.kap,S.sc,S.smax=Re,kap,sc,smax;S.d=0 if sc is None else len(sc)-1
        if sc is not None:
            J2=J+2*S.d+8;Q=J2+S.d+6;Q+=Q%2;y,w,S.T=tables(J2,Q);s=[]
            for q,(yy,ww) in enumerate(nodes(Q)): s.append(rd(sum(arb(float(c))*yy**(2*i) for i,c in enumerate(sc))*ww))
            S.sw=np.array(s);assert (S.sw>0).all() and 2*(J2+3)+2*S.d<=2*Q-1; S.J2=J2
    def __call__(S,ty,a,l,n):
        k2=ksq(l,n);mu=mult(l,n);z=len(a);a2=np.r_[a,a[-1]+2*np.arange(1,S.d+4)];Q=(1-S.kap)*bandgram(ty,a2,l,n);Qa=abs(Q);g=1.-S.kap
        if S.sc is not None:
            assert a2[-1]<S.J2;P=S.T[:,a2];f=lambda P:((P[1]*S.sw)@P[1].T/k2+(P[0]*S.sw)@P[0].T)/mu if ty==0 else (P[3]*S.sw)@P[3].T/mu
            Q=Q-S.Re*f(P);Qa=Qa+S.Re*f(abs(P));g=(g-S.Re*S.smax/bound(ty,int(a2[z])+2-ty,k2))
        g=g*(1/mu/k2 if ty==0 else 1/mu)*(1-1e-9);assert g>0
        X=Q[:z,z:];Xa=Qa[:z,z:];Q=Q[:z,:z]-X@X.T/g;Qa=Qa[:z,:z]+Xa@Xa.T/g;Q=.5*(Q+Q.T);U=sl.solve_triangular(sl.cholesky(Q),np.eye(z),trans='T')
        e=np.linalg.norm(U@Q@U.T-np.eye(z))+gam(DEPTH)*UP*(np.linalg.norm(abs(U)@Qa@abs(U).T)+z);assert e<1e-3,(e,ty,l,n);return U,e
class Op:
    def __init__(S,C,Re,Lam,pad,cl):
        S.cl=cl;S.Re=Re;S.Lw,S.Nw,S.Jw=dims(C);S.In={};S.Lam=Lam
        for l in range(int(Lam**.5/al)+2):
            for n in range(int(Lam**.5/ga)+2):
                for ty,p in KEYS:
                    a=[m for m in alist(ty,l,n,60,p,cl) if bound(ty,m+2-ty,ksq(l,n))<Lam]
                    if a: S.In[(ty,l,n,p)]=np.array(a)
        S.L1=max(k[1] for k in S.In);S.N1=max(k[2] for k in S.In);S.JX=max(int(v[-1])+2 for v in S.In.values())+pad;S.J=S.JX+S.Jw+8;S.Q=(S.JX+S.Jw+S.J+12)//2;S.Q+=S.Q%2;S.L2=S.L1+S.Lw;S.N2=S.N1+S.Nw
        assert (S.JX+3)+(S.Jw+2)+(S.J+3)<=2*S.Q-1
        S.y,S.w,S.T=tables(S.J,S.Q);S.W=fourier(C,S.T,S.y,False);S.Wa=fourier(C,S.T,S.y,True);S.U={};S.ix={};c=0;S.eG=0.
        for k,m in S.In.items():
            ty,l,n,p=k;a=alist(ty,l,n,S.JX,p,cl);G=bandgram(ty,a,l,n);i=len(m);assert (a[:i]==m).all();U=np.zeros((i,len(a)));U[:,:i]=np.eye(i)
            if len(a)>i:U[:,i:]=-sl.cho_solve(sl.cho_factor(G[i:,i:]),G[i:,:i]).T
            U=sl.solve_triangular(sl.cholesky(U@G@U.T),U,trans='T');S.U[k]=(a,U);S.ix[k]=slice(c,c+i);c+=i
            S.eG=max(S.eG,np.linalg.norm(U@G@U.T-np.eye(i))+gam(DEPTH)*UP*np.linalg.norm(abs(U)@abs(G)@abs(U).T))
        S.n=c;S.rm=sorted({k[1:] for k in S.In});S.R={};S.Ra={}
        for ty in (0,1):
            nj=max(len(S.In.get((ty,)+r,())) for r in S.rm);I=np.full((len(S.rm),nj),-1);A=np.zeros((2-ty,len(S.rm),nj,S.Q));B=np.zeros_like(A)
            for i,r in enumerate(S.rm):
                k=(ty,)+r
                if k in S.In:
                    a,U=S.U[k];z=len(U);I[i,:z]=np.arange(S.ix[k].start,S.ix[k].stop);mu=mult(r[0],r[1])
                    for h,pf in enumerate((1,0) if ty==0 else (3,)): A[h,i,:z]=U@S.T[pf][a]*S.w*mu;B[h,i,:z]=abs(U)@abs(S.T[pf][a])*S.w*mu
            S.R[ty]=(A,I);S.Ra[ty]=(B,I)
        S.rl=np.array([r[0] for r in S.rm]);S.rn=np.array([r[1] for r in S.rm]);l,n=S.rl,S.rn;A=al*l;B=ga*n;K2=A*A+B*B;z=K2==0;K2=np.where(z,1,K2);K=np.sqrt(K2)
        hr=np.array([coef(0,*r,1,1,cl) if r[0]+r[1] else 0. for r in S.rm],complex).conj();qr=np.array([coef(1,*r,1,1,cl) if r[0]+r[1] else 1. for r in S.rm],complex).conj()
        mu_,mw_=(1.,0.) if cl[0]>0 else (0.,1.);S.E=[-1j*A/K2*hr,hr,-1j*B/K2*hr,np.where(z,mu_,-1j*B/K*qr),np.where(z,mw_,1j*A/K*qr)]
    def gfun(S,ty,l1,n1,par,ab):
        rm=np.nonzero((abs(S.rl-l1)<=S.Lw)&(abs(S.rn-n1)<=S.Nw))[0]
        if not len(rm): return None
        A=np.abs if ab else (lambda z:z);F,D=S.Wa if ab else S.W;rl,rn=S.rl[rm],S.rn[rm];Ex,Hy,Ez,Cx,Cz=[A(e[rm])[:,None] for e in S.E];nc=3-ty;nr=len(rm);gc=np.zeros((3,nc,nr,S.Q));g1=np.zeros_like(gc);g2=np.zeros_like(gc)
        def add(g,c,fx,fy,fz):
            if fx is not None: g[0,c]+=(Ex*fx+Ez*fz).real;g[2,c]+=(Cx*fx+Cz*fz).real
            if fy is not None: g[1,c]+=(Hy*fy).real
        for s in ((1,-1) if l1 else (1,)):
            for t in ((1,-1) if n1 else (1,)):
                p=rl-s*l1;q=rn-t*n1;ok=(abs(p)<=S.Lw)&(abs(q)<=S.Nw)
                if not ok.any(): continue
                pi=np.clip(p,-S.Lw,S.Lw)+S.Lw;qi=np.clip(q,-S.Nw,S.Nw)+S.Nw;W=F[pi,qi]*ok[:,None,None];dW=D[pi,qi]*ok[:,None,None];a,b=al*s*l1,ga*t*n1;k2=a*a+b*b;cc=coef(ty,l1,n1,par,s,t,S.cl) if k2 else 1.
                om=A(1j*a)*W[:,0]+A(1j*b)*W[:,2];ip=A(1j*al*p)[:,None];iq=A(1j*ga*q)[:,None];cy=A(cc)
                if ty==0:
                    ex,ez=A(1j*a/k2*cc),A(1j*b/k2*cc);add(gc,1,om*ex,W[:,1]*cy,om*ez);add(gc,2,W[:,1]*ex,None,W[:,1]*ez);add(gc,0,None,om*cy,None)
                    et=ex*ip+ez*iq;add(g1,1,et*W[:,0],et*W[:,1],et*W[:,2]);add(g1,0,cy*dW[:,0],cy*dW[:,1],cy*dW[:,2])
                    uw=ex*W[:,0]+ez*W[:,2];ud=ex*dW[:,0]+ez*dW[:,2];add(g2,1,ip*uw,ud,iq*uw);add(g2,0,ip*cy*W[:,1],cy*dW[:,1],iq*cy*W[:,1])
                else:
                    k=math.sqrt(k2) if k2 else 1.;cx,cz=(A(1j*b/k*cc),A(-1j*a/k*cc)) if k2 else ((1.,0.) if S.cl[0]>0 else (0.,1.));add(gc,0,om*cx,None,om*cz);add(gc,1,W[:,1]*cx,None,W[:,1]*cz)
                    et=cx*ip+cz*iq;add(g1,0,et*W[:,0],et*W[:,1],et*W[:,2]);uw=cx*W[:,0]+cz*W[:,2];ud=cx*dW[:,0]+cz*dW[:,2];add(g2,0,ip*uw,ud,iq*uw)
        return rm,S.Re*(gc+g1),S.Re*.5*(g1+g2)
    def col(S,key,a,U,ab):
        ty,l1,n1,par=key;r=S.gfun(ty,l1,n1,par,ab)
        if r is None: return None
        rm,gL,gD=r;TT=abs(S.T) if ab else S.T;V=abs(U) if ab else U;P=[V@TT[3*ty+c][a] for c in range(3-ty)];RR=S.Ra if ab else S.R;out=[]
        for g in (gL,gD):
            o=np.zeros((S.n,len(U)));X=[sum(g[r][c][:,:,None]*P[c].T[None] for c in range(3-ty)) for r in range(3)]
            for t2,pf in ((0,(0,1)),(1,(2,))):
                A,I=RR[t2];B=sum(np.matmul(A[i][rm],X[q]) for i,q in enumerate(pf));J=I[rm];ok=J>=0;o[J[ok]]+=B[ok]
            out.append(o)
        return out
    def inblock(S):
        n=S.n;L=np.zeros((n,n));D=np.zeros((n,n));la=0.;da=0.
        for k,(a,U) in S.U.items():
            r=S.col(k,a,U,False);L[:,S.ix[k]]=r[0];D[:,S.ix[k]]=r[1];r=S.col(k,a,U,True);la+=(r[0]**2).sum();da+=(r[1]**2).sum()
        return L,D,math.sqrt(la)*UP,math.sqrt(da)*UP      # last two: Frobenius norms of the absolute-value versions
