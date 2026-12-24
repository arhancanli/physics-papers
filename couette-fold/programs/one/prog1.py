"""PROGRAM 1 (fold). Rigorous check of the bordered linearisation near a stored fold point (u0,q,R0) of steady plane Couette flow.
The rank-one term is theta <u_l,.><q_l,.> (products of V), u_l, q_l = the stored fields cut to a finite set of indices.
Every number is a double; every computed array has a companion with the same formula in absolute values. Lemma used: if an expression with +,-,* is
evaluated in floating point with at most n roundings on every path, its error is at most gamma(n)*(the expression with absolute values), gamma(n)=nu/(1-nu),
u=2^-53, for any order of the sums (also with fused operations). Complex products count three. Tables: Arb, rounded to nearest. DEPTH=4000 roundings are allowed per
entry (true number below 1500, asserted from the sizes)."""
import numpy as np, scipy.linalg as sl, sys, time, os, resource, json, math
from flint import arb, ctx, fmpq
from scipy.linalg.blas import dgemm,dtrsm
ctx.prec=300; u=2.**-53; gam=lambda n:n*u/(1-n*u); DEPTH=4000; UP=1+1e-6
def pr(*a): print(*a,flush=True)
def mem(lim=float(os.environ.get('LIM','300'))):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>lim: pr('RESULT STOP memory %.0f MB'%m); os._exit(3)
    return m
T0=time.time(); al,ga=1.14,2.5      # exact values 57/50, 5/2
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
def coef(ty,l,n,par,s,t):
    sh=(l+n)%2; X=('c' if par else 's') if sh==0 else ('s' if par else 'c'); Z=('c' if sh==0 else 's') if ty==0 else ('s' if sh==0 else 'c'); return tcv(X,l,s)*tcv(Z,n,t)
def alist(ty,l,n,J,par):
    if l+n==0: return np.arange(1,J,2) if (ty and par) else np.zeros(0,int)
    return np.arange(par,J,2) if coef(ty,l,n,par,1,1)!=0 else np.zeros(0,int)
KEYS=((0,0),(0,1),(1,0),(1,1)); mult=lambda l,n:(1+(l>0))*(1+(n>0)); ksq=lambda l,n:(al*l)**2+(ga*n)**2
def bound(ty,j,k2):  # |v|^2 >= bound ||v||^2 for fields of one mode with indices >= j only
    if ty: return k2+j*(j+1.)
    return max(k2+(j*(j+1.)+k2)/(1+k2/(j*(j-1.))),k2+2.467)
# ---------- coefficient sets: dict (ty,l,n,par)->(m,x) ----------
def split(C): return {(ty,l,n,p):(m[m%2==p],x[m%2==p]) for (ty,l,n),(m,x) in C.items() for p in (0,1) if (m%2==p).any()}
def loadsol(f,key='x'):
    d=np.load(f); Re,L,N,J,p=[float(t) for t in d['p'][2:]]; L,N,J=int(L),int(N),int(J); x=d[key]; C={};c=0
    for l in range(L+1):
        for n in range(N+1):
            for ty in (0,1):
                a=[m for m in range(J) if len(alist(ty,l,n,J,m%2)) and m in alist(ty,l,n,J,m%2) and (l/(L+.5))**p+(n/(N+.5))**p+((m+2-ty)/(J+.5))**p<=1]
                if a: C[(ty,l,n)]=(np.array(a),x[c:c+len(a)]);c+=len(a)
    assert c==len(x); return Re,split(C)
def trunc(C,L,N,J,p=3):
    lo,hi={},{}
    for (ty,l,n,q),(m,x) in C.items():
        k=(l/(L+.5))**p+(n/(N+.5))**p+((m+2-ty)/(J+.5))**p<=1
        if k.any(): lo[(ty,l,n,q)]=(m[k],x[k])
        if (~k).any(): hi[(ty,l,n,q)]=(m[~k],x[~k])
    return lo,hi
dims=lambda C:(max(k[1] for k in C),max(k[2] for k in C),max(int(v[0].max())+2-k[0] for k,v in C.items()))
def fourier(C,T,y,ab):
    """F[p+L,q+N,i,Q] and d/dy; y given: laminar flow added. ab: absolute values everywhere"""
    L,N,_=dims(C);Q=T.shape[2];F=np.zeros((2*L+1,2*N+1,3,Q),float if ab else complex);D=np.zeros_like(F);A=np.abs if ab else (lambda z:z); TT=A(T)
    for (ty,l,n,par),(m,x) in C.items():
        g=[A(x)@TT[3*ty+i][m] for i in range(3-ty)]; k2=ksq(l,n);k=math.sqrt(k2)
        for s in ((1,-1) if l else (1,)):
            for t in ((1,-1) if n else (1,)):
                a,b=al*s*l,ga*t*n
                if k2==0: F[L,N,0]+=g[0];D[L,N,0]+=g[1];continue
                cc=coef(ty,l,n,par,s,t);f=F[L+s*l,N+t*n];d=D[L+s*l,N+t*n]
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
    def __init__(S,C,Re,Lam,pad=8):
        S.Re=Re;S.Lw,S.Nw,S.Jw=dims(C);S.In={};S.Lam=Lam
        for l in range(int(Lam**.5/al)+2):
            for n in range(int(Lam**.5/ga)+2):
                for ty,p in KEYS:
                    a=[m for m in alist(ty,l,n,60,p) if bound(ty,m+2-ty,ksq(l,n))<Lam]
                    if a: S.In[(ty,l,n,p)]=np.array(a)
        S.L1=max(k[1] for k in S.In);S.N1=max(k[2] for k in S.In);S.JX=max(int(v[-1])+2 for v in S.In.values())+pad;S.J=S.JX+S.Jw+8;S.Q=(S.JX+S.Jw+S.J+12)//2;S.Q+=S.Q%2;S.L2=S.L1+S.Lw;S.N2=S.N1+S.Nw
        assert (S.JX+3)+(S.Jw+2)+(S.J+3)<=2*S.Q-1
        S.y,S.w,S.T=tables(S.J,S.Q);S.W=fourier(C,S.T,S.y,False);S.Wa=fourier(C,S.T,S.y,True);S.U={};S.ix={};c=0;S.eG=0.
        for k,m in S.In.items():
            ty,l,n,p=k;a=alist(ty,l,n,S.JX,p);G=bandgram(ty,a,l,n);i=len(m);assert (a[:i]==m).all();U=np.zeros((i,len(a)));U[:,:i]=np.eye(i)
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
        hr=np.array([coef(0,*r,1,1) if r[0]+r[1] else 0. for r in S.rm],complex).conj();qr=np.array([coef(1,*r,1,1) if r[0]+r[1] else 1. for r in S.rm],complex).conj()
        S.E=[-1j*A/K2*hr,hr,-1j*B/K2*hr,np.where(z,1.,-1j*B/K*qr),np.where(z,0.,1j*A/K*qr)]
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
                pi=np.clip(p,-S.Lw,S.Lw)+S.Lw;qi=np.clip(q,-S.Nw,S.Nw)+S.Nw;W=F[pi,qi]*ok[:,None,None];dW=D[pi,qi]*ok[:,None,None];a,b=al*s*l1,ga*t*n1;k2=a*a+b*b;cc=coef(ty,l1,n1,par,s,t) if k2 else 1.
                om=A(1j*a)*W[:,0]+A(1j*b)*W[:,2];ip=A(1j*al*p)[:,None];iq=A(1j*ga*q)[:,None];cy=A(cc)
                if ty==0:
                    ex,ez=A(1j*a/k2*cc),A(1j*b/k2*cc);add(gc,1,om*ex,W[:,1]*cy,om*ez);add(gc,2,W[:,1]*ex,None,W[:,1]*ez);add(gc,0,None,om*cy,None)
                    et=ex*ip+ez*iq;add(g1,1,et*W[:,0],et*W[:,1],et*W[:,2]);add(g1,0,cy*dW[:,0],cy*dW[:,1],cy*dW[:,2])
                    uw=ex*W[:,0]+ez*W[:,2];ud=ex*dW[:,0]+ez*dW[:,2];add(g2,1,ip*uw,ud,iq*uw);add(g2,0,ip*cy*W[:,1],cy*dW[:,1],iq*cy*W[:,1])
                else:
                    k=math.sqrt(k2) if k2 else 1.;cx,cz=(A(1j*b/k*cc),A(-1j*a/k*cc)) if k2 else (1.,0.);add(gc,0,om*cx,None,om*cz);add(gc,1,W[:,1]*cx,None,W[:,1]*cz)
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
    def tails(S,form,ab):
        for l in range(S.L2+1):
            for n in range(S.N2+1):
                for ty,par in KEYS:
                    kk=(ty,l,n,par);full=alist(ty,l,n,S.J,par);i0=len(S.In.get(kk,()));a=full[i0:]
                    if not len(a): continue
                    U,e=form(ty,a,l,n);r=S.col(kk,a,U,False)
                    if r is None: continue      # no coupling; Q_T>0 on this block was just checked
                    ra=S.col(kk,a,U,True) if ab else None
                    if i0:
                        aa,UU=S.U[kk];G=bandgram(ty,full,l,n)[:len(aa),i0:];g=UU@G@U.T
                        r[0][S.ix[kk]]+=g;r[1][S.ix[kk]]+=(1-form.kap)*g      # the unit part of L; in the energy form it carries 1-kappa
                        if ab:
                            g=abs(UU)@abs(G)@abs(U).T
                            for o in ra: o[S.ix[kk]]+=g
                    yield kk,a,U,e,r,ra
class Riesz:   # functional v -> <x,v> (product of V) of a finite field; values and absolute-value companion
    def __init__(S,C):
        S.d={}
        for (ty,l,n,p),(m,x) in C.items(): a=alist(ty,l,n,int(m.max())+6,p);z=np.zeros(len(a));z[(m-a[0])//2]=x;G=bandgram(ty,a,l,n);S.d[(ty,l,n,p)]=(a,G@z,abs(G)@abs(z))
    def on(S,key,a,U,ab=False):
        z=S.d.get(key)
        if z is None: return np.zeros(len(U))
        v=np.zeros(max(int(z[0].max()),int(a.max()))+1);v[z[0]]=z[2] if ab else z[1];v=v[a];return abs(U)@v if ab else U@v
def rank1(cfg,mode): return [Riesz(trunc(loadsol(cfg['sol'],k)[1],*cfg['cut'])[0]) for k in ('x','q')] if mode else None
def prep(cfg):
    """not rigorous: finds the matrix Y (any matrix is allowed in the check)"""
    Re,C=loadsol(cfg['sol']);lo,_=trunc(C,*cfg['cut']);O=Op(lo,Re,cfg['Lam']);n=O.n;A,B=rank1(cfg,1);th=cfg['theta'];kap,c=cfg['kappa'],cfg['c'];form=TailForm(Re,kap,cfg['s'],cfg['smax'],O.J)
    pr('  block %d, tail l<=%d n<=%d j<=%d, Q %d, W %s %.0fs mem %.0f'%(n,O.L2,O.N2,O.J,O.Q,(O.Lw,O.Nw,O.Jw),time.time()-T0,mem()));L,D,_,_=O.inblock();I=np.arange(n);L[I,I]+=1
    ai=np.zeros(n);bi=np.zeros(n)
    for k,(a,U) in O.U.items(): ai[O.ix[k]]=A.on(k,a,U);bi[O.ix[k]]=B.on(k,a,U)
    del D
    for i in range(n): L[i]+=th*ai[i]*bi
    T1=np.zeros((n,n),order='F');TL=np.zeros((n,n),order='F');N=0
    for k,a,U,e,r,_ in O.tails(form,False):
        at,bt=A.on(k,a,U),B.on(k,a,U);CL=r[0]+th*np.outer(ai,bt);CD=r[1]+th/2*(np.outer(bi,at)+np.outer(ai,bt));CL=np.asfortranarray(CL);CD=np.asfortranarray(CD);T1=dgemm(1.,CL,CD,1.,T1,trans_b=1,overwrite_c=1);TL=dgemm(1.,CL,CL,1.,TL,trans_b=1,overwrite_c=1);N+=len(U);mem()
    pr('  tail functions %d %.0fs mem %.0f'%(N,time.time()-T0,mem()));L-=T1;del T1;TL[I,I]+=1/c;TL=sl.cholesky(TL,overwrite_a=True,check_finite=False);Y=np.array(L.T,order='C').T if False else np.asfortranarray(L);del L;Y=dtrsm(1.,TL,Y,trans_a=1,overwrite_b=1);Y=dtrsm(1.,TL,Y,trans_a=0,overwrite_b=1);np.save(cfg['Y'],Y.astype(np.float32));pr('RESULT prep n %d |Y|_F %.3g %.0fs mem %.0f'%(n,np.linalg.norm(Y),time.time()-T0,mem()))
def verify_operator(cfg):
    """proves: H(v)=<L_c v,v>+c sum (L_c v)(z_i)^2 >= kappa|v|^2 on V, L_c = 1+R0 b(W_l) + theta <u_l,.> x <q_l,.>"""
    Re,C=loadsol(cfg['sol']);lo,_=trunc(C,*cfg['cut']);O=Op(lo,Re,cfg['Lam']);n=O.n;A,B=rank1(cfg,1);th=cfg['theta'];kap,c=cfg['kappa'],cfg['c'];form=TailForm(Re,kap,cfg['s'],cfg['smax'],O.J)
    assert max(k[1] for k in A.d)<=O.L2 and max(k[2] for k in A.d)<=O.N2 and max(v[0].max() for F_ in (A,B) for v in F_.d.values())<O.J
    assert (1-kap)*min((al*(O.L2+1))**2,(ga*(O.N2+1))**2)*(1-1e-9)>Re*cfg['smax']      # modes without coupling
    assert O.Q+O.J+60<700; Y=np.load(cfg['Y']).astype(float);assert Y.shape==(n,n);I=np.arange(n);nY=np.linalg.norm(Y)*UP;L,D,la,da=O.inblock();asy=abs(D-D.T).max()
    ai=np.zeros(n);bi=np.zeros(n);aa=np.zeros(n);ba=np.zeros(n)
    for k,(a,U) in O.U.items(): ai[O.ix[k]]=A.on(k,a,U);bi[O.ix[k]]=B.on(k,a,U);aa[O.ix[k]]=A.on(k,a,U,True);ba[O.ix[k]]=B.on(k,a,U,True)
    # in-block: L has the unit part G_in (kept as 1 with the error eG)
    L[I,I]+=1
    for i in range(n): L[i]+=th*ai[i]*bi
    nab=np.linalg.norm(aa)*np.linalg.norm(ba)*abs(th)*UP;D+=D.T.copy();D*=.5;K=D;del D
    for i in range(n): K[i]+=th/2*(ai[i]*bi+bi[i]*ai)
    K[I,I]+=1-kap
    gD=gam(DEPTH+n+10);err=(2*nY+1)*(O.eG*math.sqrt(n)+gD*(la+nab+2*math.sqrt(n)))+gD*(da+nab+2*math.sqrt(n))+asy*n
    nL=np.linalg.norm(L);X=Y.T@L;del L;K+=X;K+=X.T;del X;X=Y.T@Y;X*=1/c;K-=X;del X;err+=gam(n+10)*(2*nY*(nL+1)+nY*nY/c)*UP
    pr('  block %d done %.0fs mem %.0f, error so far %.2e'%(n,time.time()-T0,mem(),err));S=np.zeros((n,n),order='F');sm=0.;sM=0.;ta=tb=0.;emax=0.;N=0
    for k,a,U,e,r,ra in O.tails(form,True):
        at,bt=A.on(k,a,U),B.on(k,a,U);aA,bA=A.on(k,a,U,True),B.on(k,a,U,True);CL=r[0]+th*np.outer(ai,bt);M=r[1]+th/2*(np.outer(bi,at)+np.outer(ai,bt))+Y.T@CL
        nl=np.linalg.norm(ra[0])+abs(th)*np.linalg.norm(aa)*np.linalg.norm(bA);nd=np.linalg.norm(ra[1])+abs(th)*(np.linalg.norm(ba)*np.linalg.norm(aA)+np.linalg.norm(aa)*np.linalg.norm(bA));sm+=(gD*UP*(nd+nY*nl))**2;sM+=(M*M).sum();M=np.asfortranarray(M);S=dgemm(1.,M,M,1.,S,trans_b=1,overwrite_c=1)
        ta+=(np.linalg.norm(at)+gam(DEPTH)*np.linalg.norm(aA))**2;tb+=(np.linalg.norm(bt)+gam(DEPTH)*np.linalg.norm(bA))**2;emax=max(emax,e);N+=len(U);mem()
    # tail: Q_T(v2)+theta a_T b_T >= (1-emax-|theta||a_T||b_T|)... in the coordinates where U Q' U^T is within emax of 1
    lost=emax+abs(th)*math.sqrt(ta*tb)*UP*(1+2*emax);fac=1/(1-lost)*(1+1e-12);eS=fac*(2*math.sqrt(sM*sm)+sm+gam(N+5000)*sM)*UP;S*=fac;K-=S;err+=eS+gam(20)*(np.linalg.norm(K)+np.linalg.norm(S))
    pr('  tail functions %d %.0fs mem %.0f: |a_T| %.2e |b_T| %.2e eps_max %.1e factor %.6f tr S %.3g error of S %.2e total error %.2e'%(N,time.time()-T0,mem(),ta**.5,tb**.5,emax,fac,sM,eS,err))
    for i in range(0,n,200): x=.5*(K[i:i+200,i:]+K[i:,i:i+200].T);K[i:i+200,i:]=x;K[i:,i:i+200]=x.T
    lm=sl.eigh(K,eigvals_only=True,subset_by_index=[0,1]);tr=abs(np.diag(K)).sum();sh=err+2*gam(n+2)*tr*1.01;K[I,I]-=sh
    try: sl.cholesky(K,overwrite_a=True,check_finite=True);ok=True
    except sl.LinAlgError: ok=False
    pr('  smallest eigenvalues before the shift (floating point) %.5f %.5f'%tuple(lm));pr('RESULT operator %s: H >= kappa |v|^2 with kappa %.4g c %g, shift %.2e, eps_G %.1e, block %d, tail functions %d, %.0fs mem %.0f'%('OK' if ok else 'FAIL',kap,c,sh,O.eG,n,N,time.time()-T0,mem()));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'prep':prep,'op':verify_operator}[sys.argv[1]](cfg)
