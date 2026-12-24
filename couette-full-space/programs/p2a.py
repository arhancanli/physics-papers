"""PROGRAM 2, matrix elements, written separately from program 1 (no import from it). Real cosine/sine fields, unnormalised Legendre profiles, Clenshaw-Curtis points in y, products by exact trigonometric integrals or on a physical grid.
Box 2pi/1, 2pi/(7/4). Symmetry class c = (a,b): a = +1/-1 even/odd under the shift-reflection, b = +1/-1 even/odd under the inversion (both as symmetries of the flow, which has c = (1,1)).
Error rule: an expression with + - * and at most n roundings on a path has the error gamma(n)*(same expression with absolute values)."""
import sys,json,time,math,os,resource,tempfile
import numpy as np, scipy.linalg as sl
import mpmath as mp
mp.mp.prec=260; U0=2.**-53; DP=3000; g_=lambda n:n*U0/(1-n*U0); GA=g_(DP); T0=time.time(); AX,AZ=1.0,1.75; FL=(1,1); CLS=dict(SSS=(1,1),AAS=(-1,1),ASA=(-1,-1),SAA=(1,-1)); ST=1+1e-6
def say(*a): print(*a,flush=True)
def mem(lim=float(os.environ.get('LIM','300'))):
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>lim: say('RESULT STOP memory %.0f MB'%m); os._exit(3)
    return m
def cheb(M):        # Clenshaw-Curtis, M even: points cos(pi k/M), weights exact for degree <= M+1 (symmetric rule), all positive
    ys=[mp.cos(mp.pi*k/M) for k in range(M+1)];ws=[]
    for k in range(M+1):
        s=mp.mpf(1)
        for j in range(1,M//2+1): s-=(1 if 2*j==M else 2)*mp.cos(2*mp.pi*j*k/M)/(4*j*j-1)
        ws.append(s*(1 if k in (0,M) else 2)/M)
    return ys,ws
def legtab(jm,ys):  # P[0..jm+2] at mp points, exact values rounded to double
    R=np.zeros((jm+3,len(ys)))
    for q,y in enumerate(ys):
        a,b=mp.mpf(1),y;R[0,q]=1.;R[1,q]=float(b)
        for j in range(1,jm+2): a,b=b,((2*j+1)*y*b-j*a)/(j+1);R[j+1,q]=float(b) if abs(b)>mp.mpf(10)**-60 else 0.
    return R
class Y:            # profiles: 'p0','p1','p2' = phi_j, phi_j', phi_j''=P_j (j>=2); 't0','t1' = psi_j, psi_j'=P_j (j>=1); rows j
    def __init__(S,jm,M):
        ys,ws=cheb(M);S.y=np.array([float(t) for t in ys]);S.w=np.array([float(t) for t in ws]);S.ys=ys;S.M=M;P=legtab(jm+2,ys);n=len(ys);S.f={k:np.zeros((jm+1,n)) for k in ('p0','p1','p2','t0','t1')};S.a={}
        # differences of Legendre values are formed in floating point; their absolute-value companions are stored too
        ab=abs(P);S.a={k:np.zeros((jm+1,n)) for k in S.f}
        for j in range(1,jm+1):
            S.f['t1'][j]=P[j];S.f['t0'][j]=(P[j+1]-P[j-1])/(2*j+1);S.a['t1'][j]=ab[j];S.a['t0'][j]=(ab[j+1]+ab[j-1])/(2*j+1)
            if j>1:
                S.f['p2'][j]=P[j];S.f['p1'][j]=S.f['t0'][j];S.a['p2'][j]=ab[j];S.a['p1'][j]=S.a['t0'][j]
                S.f['p0'][j]=((P[j+2]-P[j])/(2*j+3)-(P[j]-P[j-2])/(2*j-1))/(2*j+1);S.a['p0'][j]=((ab[j+2]+ab[j])/(2*j+3)+(ab[j]+ab[j-2])/(2*j-1))/(2*j+1)
k2_=lambda l,n:(AX*l)**2+(AZ*n)**2; av=lambda l,n:(.5 if l else 1.)*(.5 if n else 1.)
def types(kind,l,n,e,c):
    """trig types (0 cos, 1 sin) of the potential of a function with j = e mod 2, from the two sign conditions on the velocity component v (kind P) or u, w (kind T); None if the function vanishes"""
    a,b=c
    if l+n==0: return (0,0) if kind=='T' and (e==0)==(b>0) else None
    # shift-reflection: v(x+pi/alpha,y,pi/gamma-z) = a v: (-1)^(l+n) (+1 cos z, -1 sin z) = a. Toroidal: u ~ d_z of the potential, so the z-type is the other one
    zt=0 if (-1)**(l+n)*a>0 else 1
    if kind=='T': zt=1-zt
    # inversion: v(-x) = -b v(x): (parity of x)(parity of z)(parity of y)=-b ; phi_j has parity e ; T: u = psi_j d_z(pot), psi_j has parity e+1, d_z changes the z-parity: together again x-parity z-parity (-1)^e = -b
    sg=-b*(-1)**e*(-1)**zt;xt=0 if sg>0 else 1
    return None if (xt==1 and l==0) or (zt==1 and n==0) else (xt,zt)
def jl(kind,l,n,e,jm,c): return np.arange((2 if kind=='P' else 1)+((e-(2 if kind=='P' else 1))%2),jm+1,2) if types(kind,l,n,e,c) else np.zeros(0,int)
dt=lambda t,a:(1,-a) if t==0 else (0,a)       # derivative of cos(a.)/sin(a.): new type, factor
def comps(kind,l,n,e,c):   # list over x,y,z of (profile level, factor, tx, tz) ; profile level counts derivatives of p0 / t0
    X,Z=types(kind,l,n,e,c);k2=k2_(l,n)
    if l+n==0: return [(0,1.,0,0),None,None] if c[0]>0 else [None,None,(0,1.,0,0)]
    xt,xf=dt(X,AX*l);zt,zf=dt(Z,AZ*n)
    if kind=='P': return [(1,xf/k2,xt,Z) if l else None,(0,1.,X,Z),(1,zf/k2,X,zt) if n else None]
    k=math.sqrt(k2);return [(0,zf/k,X,zt) if n else None,None,(0,-xf/k,xt,Z) if l else None]
def rate(kind,j,k2): return k2+j*(j+1.) if kind=='T' else k2+max((j*(j+1.)+k2)/(1+k2/(j*(j-1.))),2.467)
class Field:        # list of (kind,l,n,e,js,x) with unnormalised Legendre coefficients
    def __init__(S,c=FL): S.t=[];S.c=c
    def dims(S): return max(t[1] for t in S.t),max(t[2] for t in S.t),max(int(t[4].max()) for t in S.t)
    def arrays(S,Yt,ab,lam):
        """V[i][l,n,tx,tz,y] and G[d][i][...] (d = derivative direction)"""
        L,N,_=S.dims();m=len(Yt.y);V=np.zeros((3,L+1,N+1,2,2,m));G=np.zeros((3,3,L+1,N+1,2,2,m));f=Yt.a if ab else Yt.f;A=abs if ab else (lambda z:z)
        for kind,l,n,e,js,x in S.t:
            ch='p' if kind=='P' else 't';pr=[A(x)@f[ch+str(d)][js] for d in range(3 if kind=='P' else 2)]
            for i,q in enumerate(comps(kind,l,n,e,S.c)):
                if q is None: continue
                d,fa,tx,tz=q;V[i,l,n,tx,tz]+=A(fa)*pr[d];G[1,i,l,n,tx,tz]+=A(fa)*pr[d+1]
                if l: t,h=dt(tx,AX*l);G[0,i,l,n,t,tz]+=A(h*fa)*pr[d]
                if n: t,h=dt(tz,AZ*n);G[2,i,l,n,tx,t]+=A(h*fa)*pr[d]
        if lam: V[0,0,0,0,0]+=A(Yt.y);G[1,0,0,0,0,0]+=1
        return V,G
def read(path,rows=None,c=FL):
    """stored coefficients belong to profiles normalised with sqrt(j+1/2); rows None: the flow; else list of fields of the class c"""
    d=np.load(path);assert tuple(d['p'][:2])==(AX,AZ);ix=d['idx'].astype(int);out=[]
    for x in ([d['x']] if rows is None else [d['x'][r] for r in rows]):
        B={}
        for (ty,l,n,j),v in zip(ix,x*np.sqrt(ix[:,3]+.5)): B.setdefault(('PT'[ty],int(l),int(n),int(j)%2),{})[int(j)]=v
        F=Field(c)
        for (kind,l,n,e),v in B.items():
            assert types(kind,l,n,e,c) is not None,(kind,l,n,e);js=np.arange(min(v),max(v)+1,2);F.t.append((kind,l,n,e,js,np.array([v.get(j,0.) for j in js])))
        out.append(F)
    return (float(d['p'][2]),out[0]) if rows is None else out
def cutfield(F,L,N,J,p=3):
    lo,hi=Field(F.c),Field(F.c)
    for kind,l,n,e,js,x in F.t:
        s=(l/(L+.5))**p+(n/(N+.5))**p+(js/(J+.5))**p<=1
        if s.any(): lo.t.append((kind,l,n,e,js[s],x[s]))
        if (~s).any(): hi.t.append((kind,l,n,e,js[~s],x[~s]))
    return lo,hi
def gramq(kind,js,l,n,Yt,ab=False,s=None):  # energy form (s None) or int s(y)|v|^2, by quadrature
    f=Yt.a if ab else Yt.f;k2=k2_(l,n);h=av(l,n);w=Yt.w if s is None else Yt.w*s;b=lambda k:(f[k][js]*w)@f[k][js].T
    if kind=='P': return h*(b('p2')/k2+2*b('p1')+k2*b('p0')) if s is None else h*(b('p1')/k2+b('p0'))
    return h*(b('t1')+k2*b('t0')) if s is None else h*b('t0')
class TailB:        # tail form (1-kap)G-Re int s|v|^2 on indices from js[0] on, with a Schur bound for the indices beyond js[-1]
    def __init__(S,Re,kap,s,smax,jm):
        S.Re,S.kap,S.s,S.smax=Re,kap,s,smax;S.d=0 if s is None else len(s)-1;S.jm=jm+2*S.d+10;S.Y=Y(S.jm,2*((2*(S.jm+3)+2*S.d)//2+1));S.sy=None if s is None else np.array([float(sum(mp.mpf(float(c))*t**(2*i) for i,c in enumerate(s))) for t in S.Y.ys])
    def __call__(S,kind,js,l,n):
        ext=np.r_[js,js[-1]+2*np.arange(1,S.d+4)];assert ext[-1]<=S.jm;z=len(js);Q=(1-S.kap)*gramq(kind,ext,l,n,S.Y);Qa=(1-S.kap)*gramq(kind,ext,l,n,S.Y,True);g=1-S.kap
        if S.s is not None: Q=Q-S.Re*gramq(kind,ext,l,n,S.Y,False,S.sy);Qa=Qa+S.Re*gramq(kind,ext,l,n,S.Y,True,S.sy);g-=S.Re*S.smax/rate(kind,int(ext[z]),k2_(l,n))
        assert g>0;P2=2/(2*ext[z:]+1.);dg=g*(1-1e-9)*av(l,n)*P2/(k2_(l,n) if kind=='P' else 1.)      # diagonal lower bound for the far block (int P_j^2=2/(2j+1))
        E=Q[:z,z:]/dg;q=Q[:z,:z]-E@Q[:z,z:].T;qa=Qa[:z,:z]+(Qa[:z,z:]/dg)@Qa[:z,z:].T;q=.5*(q+q.T);W=sl.solve_triangular(sl.cholesky(q,lower=True),np.eye(z),lower=True)
        ep=np.linalg.norm(W@q@W.T-np.eye(z))+GA*ST*(np.linalg.norm(abs(W)@qa@abs(W).T)+z);assert ep<1e-3,ep;return W,ep
def trip(a,b,c):    # average of t1(l1 x)t2(l2 x)t3(l3 x) for all types and wave numbers: exact multiples of 1/4
    m=2*(a+b+c)+2;x=2*np.pi*np.arange(m)/m;f=lambda k:np.stack([np.cos(np.outer(np.arange(k+1),x)),np.sin(np.outer(np.arange(k+1),x))]);T=np.einsum('sax,tbx,ucx->stuabc',f(a),f(b),f(c),optimize=True)/m;R=np.round(4*T)/4;assert abs(T-R).max()<1e-9;return R
class Form:
    def __init__(S,F,Re,Lam,pad,c):
        S.c=c;S.Re=Re;S.lw,S.nw,S.jw=F.dims();S.B={};lm,nm=int(Lam**.5/AX)+1,int(Lam**.5/AZ)+1
        for l in range(lm+1):
            for n in range(nm+1):
                for kind in 'PT':
                    for e in (0,1):
                        js=[j for j in jl(kind,l,n,e,80,c) if rate(kind,j,k2_(l,n))<Lam]
                        if js: S.B[(kind,l,n,e)]=np.array(js)
        S.lm=max(k[1] for k in S.B);S.nm=max(k[2] for k in S.B);jx=max(int(v[-1]) for v in S.B.values());S.jx=jx+pad;S.jt=S.jx+S.jw+7;deg=(S.jx+2)+(S.jw+2)+(S.jt+2);S.Y=Y(S.jt,2*(deg//2+1));S.l2=S.lm+S.lw;S.n2=S.nm+S.nw
        S.W={ab:F.arrays(S.Y,ab,True) for ab in (False,True)};S.TX=trip(S.lm,S.lw,S.l2);S.TZ=trip(S.nm,S.nw,S.n2);S.ix={};S.C={};S.eg=0.;cnt=0
        for k,js in S.B.items():
            kind,l,n,e=k;al=jl(kind,l,n,e,S.jx,S.c);z=len(js);G=gramq(kind,al,l,n,S.Y);C=np.hstack([np.eye(z),np.zeros((z,len(al)-z))])
            if len(al)>z: C[:,z:]=-np.linalg.solve(G[z:,z:],G[z:,:z]).T
            C[:max(0,z-(2 if kind=='P' else 1)),z:]=0.      # these products vanish exactly (band of the Gram matrix); the quadrature leaves 1e-17
            q=C@G@C.T;C=sl.solve_triangular(np.linalg.cholesky(.5*(q+q.T)),C,lower=True);S.C[k]=(al,C);S.ix[k]=slice(cnt,cnt+z);cnt+=z;S.eg=max(S.eg,np.linalg.norm(C@G@C.T-np.eye(z))+GA*ST*np.linalg.norm(abs(C)@gramq(kind,al,l,n,S.Y,True)@abs(C).T))
        S.n=cnt;S.row={ab:{k:{lv:(abs(C)@S.Y.a[('p' if k[0]=='P' else 't')+str(lv)][al] if ab else C@S.Y.f[('p' if k[0]=='P' else 't')+str(lv)][al])*S.Y.w for lv in ((0,1) if k[0]=='P' else (0,))} for k,(al,C) in S.C.items()} for ab in (False,True)}
    def block(S,key,js,W,ab):
        """couplings (rows: block functions, columns: W*basis of the mode key) of <Lv,phi> and of the symmetric part, without the Gram part"""
        kind,lc,nc,e=key;A=abs if ab else (lambda z:z);V,G=S.W[ab];f=S.Y.a if ab else S.Y.f;c='p' if kind=='P' else 't';CP=[A(W)@f[c+str(d)][js] for d in range(3 if kind=='P' else 2)]
        cc=comps(kind,lc,nc,e,S.c);g={}      # g[(i,tx,tz,level_col)] -> [L-part, D-part] arrays [l,n,y] multiplying the row component i of trig type tx,tz
        def put(i,lev,txc,tzc,fac,Arr,which):     # Arr[lw,nw,tx,tz,y]
            for tr in (0,1):
                for tq in (0,1):
                    tw,tv=(tr+txc)%2,(tq+tzc)%2;P=Arr[:,:,tw,tv]
                    if not P.any(): continue
                    r=np.tensordot(S.TX[tr,tw,txc][:,:,lc],P,(1,0));r=np.einsum('nm,lmy->lny',S.TZ[tq,tv,tzc][:,:,nc],r)
                    if not r.any(): continue
                    z=g.setdefault((i,tr,tq,lev),[0.,0.])
                    if which[0]: z[0]=z[0]+S.Re*A(fac)*r
                    if which[1]: z[1]=z[1]+S.Re*.5*A(fac)*r
        for i,q in enumerate(cc):
            if q is None: continue
            d,fa,tx,tz=q                                   # component i of v
            put(i,d+1,tx,tz,fa,V[1],(1,0))                 # W_y dv_i/dy phi_i
            if lc: t,h=dt(tx,AX*lc);put(i,d,t,tz,fa*h,V[0],(1,0))
            if nc: t,h=dt(tz,AZ*nc);put(i,d,tx,t,fa*h,V[2],(1,0))
            for k in range(3): put(k,d,tx,tz,fa,G[i,k],(1,1)); put(k,d,tx,tz,fa,G[k,i],(0,1))   # v_i d_i W_k phi_k ; phi_k d_k W_i v_i
        OL=np.zeros((S.n,len(W)));OD=np.zeros((S.n,len(W)))
        for k,sl_ in S.ix.items():
            kr,l,n,er=k
            if abs(l-lc)>S.lw or abs(n-nc)>S.nw: continue
            for which,O in ((0,OL),(1,OD)):
                acc={}
                for i,q in enumerate(comps(kr,l,n,er,S.c)):
                    if q is None: continue
                    d,fa,tx,tz=q
                    for lev in range(len(CP)):
                        z=g.get((i,tx,tz,lev))
                        if z is None or isinstance(z[which],float): continue
                        acc.setdefault(d,0.);acc[d]=acc[d]+(A(fa)*z[which][l,n])*CP[lev]
                for d,X in acc.items(): O[sl_]+=S.row[ab][k][d]@X.T
        return OL,OD
def pick(F): return {(t[0],t[1],t[2],t[3]):(t[4],t[5]) for t in F.t}
