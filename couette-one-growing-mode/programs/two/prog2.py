"""PROGRAM 2, written separately from program 1 (no import from it). Real cosine/sine fields, unnormalised Legendre profiles, Clenshaw-Curtis points in y,
the squares completed with X = (1/c+TLL)^-1 B computed here (no stored matrix), residuals by products on a physical grid.
Error rule: an expression with + - * and at most n roundings on a path has the error gamma(n)*(same expression with absolute values)."""
import sys,json,time,math,os,resource,tempfile
import numpy as np, scipy.linalg as sl
import mpmath as mp
mp.mp.prec=260; U0=2.**-53; DP=3000; g_=lambda n:n*U0/(1-n*U0); GA=g_(DP); T0=time.time(); AX,AZ=1.14,2.5; ST=1+1e-6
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
def types(kind,l,n,e):  # e = parity of j (0/1). trig types of the potential: 0 cos, 1 sin; None if the function vanishes
    if l+n==0: return (0,0) if kind=='T' and e==0 else None
    par=e if kind=='P' else 1-e; sh=(l+n)%2; X=0 if (par==1)==(sh==0) else 1; Z=(0 if sh==0 else 1) if kind=='P' else (1 if sh==0 else 0)
    return None if (X==1 and l==0) or (Z==1 and n==0) else (X,Z)
def jl(kind,l,n,e,jm): return np.arange((2 if kind=='P' else 1)+((e-(2 if kind=='P' else 1))%2),jm+1,2) if types(kind,l,n,e) else np.zeros(0,int)
dt=lambda t,a:(1,-a) if t==0 else (0,a)       # derivative of cos(a.)/sin(a.): new type, factor
def comps(kind,l,n,e):   # list over x,y,z of (profile level, factor, tx, tz) ; profile level counts derivatives of p0 / t0
    X,Z=types(kind,l,n,e);k2=k2_(l,n)
    if l+n==0: return [(0,1.,0,0),None,None]
    xt,xf=dt(X,AX*l);zt,zf=dt(Z,AZ*n)
    if kind=='P': return [(1,xf/k2,xt,Z) if l else None,(0,1.,X,Z),(1,zf/k2,X,zt) if n else None]
    k=math.sqrt(k2);return [(0,zf/k,X,zt) if n else None,None,(0,-xf/k,xt,Z) if l else None]
def rate(kind,j,k2): return k2+j*(j+1.) if kind=='T' else k2+max((j*(j+1.)+k2)/(1+k2/(j*(j-1.))),2.467)
class Field:        # list of (kind,l,n,e,js,x) with unnormalised Legendre coefficients
    def __init__(S): S.t=[]
    def dims(S): return max(t[1] for t in S.t),max(t[2] for t in S.t),max(int(t[4].max()) for t in S.t)
    def arrays(S,Yt,ab,lam):
        """V[i][l,n,tx,tz,y] and G[d][i][...] (d = derivative direction)"""
        L,N,_=S.dims();m=len(Yt.y);V=np.zeros((3,L+1,N+1,2,2,m));G=np.zeros((3,3,L+1,N+1,2,2,m));f=Yt.a if ab else Yt.f;A=abs if ab else (lambda z:z)
        for kind,l,n,e,js,x in S.t:
            c='p' if kind=='P' else 't';pr=[A(x)@f[c+str(d)][js] for d in range(3 if kind=='P' else 2)]
            for i,q in enumerate(comps(kind,l,n,e)):
                if q is None: continue
                d,fa,tx,tz=q;V[i,l,n,tx,tz]+=A(fa)*pr[d];G[1,i,l,n,tx,tz]+=A(fa)*pr[d+1]
                if l: t,h=dt(tx,AX*l);G[0,i,l,n,t,tz]+=A(h*fa)*pr[d]
                if n: t,h=dt(tz,AZ*n);G[2,i,l,n,tx,t]+=A(h*fa)*pr[d]
        if lam: V[0,0,0,0,0]+=A(Yt.y);G[1,0,0,0,0,0]+=1
        return V,G
def read(path,rows=None):
    d=np.load(path);out=[]
    if rows is None:
        Re,L,N,J,p=[float(t) for t in d['p'][2:]];F=Field();c=0;x=d['x']
        for l in range(int(L)+1):
            for n in range(int(N)+1):
                for kind in 'PT':
                    js=np.array([j for j in range(2 if kind=='P' else 1,int(J)+2) if types(kind,l,n,j%2) and (l/(L+.5))**p+(n/(N+.5))**p+(j/(J+.5))**p<=1 and j-(2 if kind=='P' else 1)<int(J)],int)
                    if len(js):
                        z=x[c:c+len(js)]*np.sqrt(js+.5);c+=len(js)
                        for e in (0,1):
                            s=js%2==e
                            if s.any(): F.t.append((kind,l,n,e,js[s],z[s]))
        assert c==len(x);return Re,F
    for r in rows:
        F=Field()
        for k in d.files:
            if k=='mu': continue
            ty,l,n=map(int,k.split('_'));kind='PT'[ty];js=d[k][0].astype(int)+2-ty;z=d[k][r]*(np.sqrt(js+.5) if r<3 else 1/np.sqrt(js+.5))
            for e in (0,1):
                s=js%2==e
                if s.any(): F.t.append((kind,l,n,e,js[s],z[s]))
        out.append(F)
    return out
def cutfield(F,L,N,J,p=3):
    lo,hi=Field(),Field()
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
    def __init__(S,F,Re,Lam,pad):
        S.Re=Re;S.lw,S.nw,S.jw=F.dims();S.B={};lm,nm=int(Lam**.5/AX)+1,int(Lam**.5/AZ)+1
        for l in range(lm+1):
            for n in range(nm+1):
                for kind in 'PT':
                    for e in (0,1):
                        js=[j for j in jl(kind,l,n,e,80) if rate(kind,j,k2_(l,n))<Lam]
                        if js: S.B[(kind,l,n,e)]=np.array(js)
        S.lm=max(k[1] for k in S.B);S.nm=max(k[2] for k in S.B);jx=max(int(v[-1]) for v in S.B.values());S.jx=jx+pad;S.jt=S.jx+S.jw+7;deg=(S.jx+2)+(S.jw+2)+(S.jt+2);S.Y=Y(S.jt,2*(deg//2+1));S.l2=S.lm+S.lw;S.n2=S.nm+S.nw
        S.W={ab:F.arrays(S.Y,ab,True) for ab in (False,True)};S.TX=trip(S.lm,S.lw,S.l2);S.TZ=trip(S.nm,S.nw,S.n2);S.ix={};S.C={};S.eg=0.;c=0
        for k,js in S.B.items():
            kind,l,n,e=k;al=jl(kind,l,n,e,S.jx);z=len(js);G=gramq(kind,al,l,n,S.Y);C=np.hstack([np.eye(z),np.zeros((z,len(al)-z))])
            if len(al)>z: C[:,z:]=-np.linalg.solve(G[z:,z:],G[z:,:z]).T
            C[:max(0,z-(2 if kind=='P' else 1)),z:]=0.      # these products vanish exactly (band of the Gram matrix); the quadrature leaves 1e-17
            q=C@G@C.T;C=sl.solve_triangular(np.linalg.cholesky(.5*(q+q.T)),C,lower=True);S.C[k]=(al,C);S.ix[k]=slice(c,c+z);c+=z;S.eg=max(S.eg,np.linalg.norm(C@G@C.T-np.eye(z))+GA*ST*np.linalg.norm(abs(C)@gramq(kind,al,l,n,S.Y,True)@abs(C).T))
        S.n=c;S.row={ab:{k:{lv:(abs(C)@S.Y.a[('p' if k[0]=='P' else 't')+str(lv)][al] if ab else C@S.Y.f[('p' if k[0]=='P' else 't')+str(lv)][al])*S.Y.w for lv in ((0,1) if k[0]=='P' else (0,))} for k,(al,C) in S.C.items()} for ab in (False,True)}
    def block(S,key,js,W,ab):
        """couplings (rows: block functions, columns: W*basis of the mode key) of <Lv,phi> and of the symmetric part, without the Gram part"""
        kind,lc,nc,e=key;A=abs if ab else (lambda z:z);V,G=S.W[ab];f=S.Y.a if ab else S.Y.f;c='p' if kind=='P' else 't';CP=[A(W)@f[c+str(d)][js] for d in range(3 if kind=='P' else 2)]
        cc=comps(kind,lc,nc,e);g={}      # g[(i,tx,tz,level_col)] -> [L-part, D-part] arrays [l,n,y] multiplying the row component i of trig type tx,tz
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
                for i,q in enumerate(comps(kr,l,n,er)):
                    if q is None: continue
                    d,fa,tx,tz=q
                    for lev in range(len(CP)):
                        z=g.get((i,tx,tz,lev))
                        if z is None or isinstance(z[which],float): continue
                        acc.setdefault(d,0.);acc[d]=acc[d]+(A(fa)*z[which][l,n])*CP[lev]
                for d,X in acc.items(): O[sl_]+=S.row[ab][k][d]@X.T
        return OL,OD
def pick(F): return {(t[0],t[1],t[2],t[3]):(t[4],t[5]) for t in F.t}
def onf(D,key,js,W,ab=False):
    if key not in D: return np.zeros(len(W))
    j,x=D[key];v=np.zeros(max(int(j.max()),int(js.max()))+1);v[j]=x;return abs(W)@abs(v[js]) if ab else W@v[js]
def operator(cfg,kap,c,ratio,pad,ctl=''):
    """ctl: 'nodefl' = control run without the rank-one term (theta=0): must be refused at kappa 0.12; 'sign' = strain part with the wrong sign (this makes the form LARGER, so it is no control; kept for the record)"""
    sg=-1. if ctl=='sign' else 1.
    Re,F=read(cfg['sol']);lo,_=cutfield(F,*cfg['cut']);S=Form(lo,Re,cfg['Lam']*ratio,pad);n=S.n;I=np.arange(n);A,B=[pick(f) for f in read(cfg['low'],(3,4))];th=0. if ctl=='nodefl' else cfg['theta'];tb=TailB(Re,kap,cfg['s'],cfg['smax'],S.jt);assert DP>6*(S.jt+S.Y.M//4+60)
    assert max(k[1] for k in A)<=S.l2 and max(k[2] for k in A)<=S.n2 and max(v[0].max() for v in A.values())<=S.jt and (1-kap)*min((AX*(S.l2+1))**2,(AZ*(S.n2+1))**2)*(1-1e-9)>Re*cfg['smax']
    say('  P2 block %d (cutoff %.1f), tail l<=%d n<=%d j<=%d, %d points in y, %.0fs mem %.0f'%(n,cfg['Lam']*ratio,S.l2,S.n2,S.jt,S.Y.M+1,time.time()-T0,mem()))
    L=np.zeros((n,n));K=np.zeros((n,n));da=0.;lr=np.zeros(n)
    for k,(js,C) in S.C.items():
        r=S.block(k,js,C,False);L[:,S.ix[k]]=r[0];K[:,S.ix[k]]=sg*r[1];r=S.block(k,js,C,True);lr+=(r[0]**2).sum(1);da+=(r[1]**2).sum()
    ai,bi,aa,ba=[np.zeros(n) for _ in range(4)]
    for k,(js,C) in S.C.items(): s=S.ix[k];ai[s]=onf(A,k,js,C);bi[s]=onf(B,k,js,C);aa[s]=onf(A,k,js,C,True);ba[s]=onf(B,k,js,C,True)
    na,nb=np.linalg.norm(aa)*ST,np.linalg.norm(ba)*ST;L[I,I]+=1;K[I,I]+=1-kap
    for i in range(n): L[i]+=th*ai[i]*bi;K[i]+=th/2*(ai[i]*bi+bi[i]*ai)
    lr=ST*(np.sqrt(lr)+abs(th)*aa*nb+2)      # row norms of the absolute-value version of L (rank-one and unit part included)
    eg=S.eg;eK=GA*ST*(math.sqrt(da)+abs(th)*na*nb+2*math.sqrt(n))+S.eg*math.sqrt(n);rho=np.zeros(n);sig=np.zeros(n);cl=np.zeros(n);cd=np.zeros(n)
    LD=np.zeros((n,n));UU=np.zeros((n,n));dD=np.zeros(n);ta=tbb=0.;emax=0.;cnt=0;buf=[[],[]];st=[0,0,0]      # st: columns in the buffer, widest buffer, number of buffers
    def flush():
        if not st[0]: return
        A_,B_=np.hstack(buf[0]),np.hstack(buf[1]);buf[0].clear();buf[1].clear();st[1]=max(st[1],st[0]);st[2]+=1;st[0]=0;cl[:]+=(A_**2).sum(1);cd[:]+=(B_**2).sum(1)
        for i in range(0,n,128):      # UU: LL on and above the diagonal, DD below it (its diagonal in dD); both are symmetric
            t=slice(i,min(n,i+128));LD[t]+=A_[t]@B_.T;UU[t,t.stop:]+=A_[t]@A_[t.stop:].T;UU[t,:i]+=B_[t]@B_[:i].T;a_=A_[t]@A_[t].T;b_=B_[t]@B_[t].T;UU[t,t]+=np.triu(a_)+np.tril(b_,-1);dD[t]+=np.diag(b_)
    for l in range(S.l2+1):
        for m in range(S.n2+1):
            for kind in 'PT':
                for e in (0,1):
                    k=(kind,l,m,e);full=jl(kind,l,m,e,S.jt);i0=len(S.B.get(k,()));js=full[i0:]
                    if not len(js): continue
                    W,ep=tb(kind,js,l,m);emax=max(emax,ep);CL,CD=S.block(k,js,W,False);CD*=sg;aL,aD=S.block(k,js,W,True)
                    if i0:
                        al,C=S.C[k];g=C@gramq(kind,full,l,m,S.Y)[:len(al),i0:]@W.T;ga=abs(C)@gramq(kind,full,l,m,S.Y,True)[:len(al),i0:]@abs(W).T;s=S.ix[k];CL[s]+=g;CD[s]+=(1-kap)*g;aL[s]+=ga;aD[s]+=ga
                    at,bt,ata,bta=onf(A,k,js,W),onf(B,k,js,W),onf(A,k,js,W,True),onf(B,k,js,W,True);CL=CL+th*np.outer(ai,bt);CD=CD+th/2*(np.outer(bi,at)+np.outer(ai,bt))
                    aL+=abs(th)*np.outer(aa,bta);aD+=abs(th)/2*(np.outer(ba,ata)+np.outer(aa,bta));rho+=(aL**2).sum(1);sig+=(aD**2).sum(1);buf[0].append(CL);buf[1].append(CD);st[0]+=CL.shape[1]
                    if st[0]>=200: flush()
                    ta+=(np.linalg.norm(at)+GA*np.linalg.norm(ata))**2;tbb+=(np.linalg.norm(bt)+GA*np.linalg.norm(bta))**2;cnt+=len(js);mem()
    flush();fac=1/(1-emax-abs(th)*math.sqrt(ta*tbb)*(1+1e-2))*(1+1e-12);rho,cl,cd=[ST*np.sqrt(t) for t in (rho,cl,cd)];sg_=ST*math.sqrt(sig.sum());ncd=np.linalg.norm(cd)*ST
    LD*=fac;UU*=fac;dD*=fac
    say('  P2 tail functions %d in %d buffers, factor %.6f, eps %.1e, eps_G %.1e, %.0fs mem %.0f'%(cnt,st[2],fac,emax,S.eg,time.time()-T0,mem()))
    trD=float(dD.sum());nK=np.linalg.norm(K);nd=float((dD**2).sum())
    for i in range(0,n,128):          # K-=f DD, then the upper triangle is mirrored: UU becomes f LL
        t=slice(i,min(n,i+128));b_=np.tril(UU[t,t],-1);nd+=2*float((UU[t,:i]**2).sum()+(b_**2).sum());K[t,:i]-=UU[t,:i];K[:i,t]-=UU[t,:i].T;K[t,t]-=b_+b_.T+np.diag(dD[t]);a_=np.triu(UU[t,t]);UU[t,t]=a_+np.triu(a_,1).T
        UU[t,:i]=UU[:i,t].T
    nK+=math.sqrt(nd);LL=UU;del UU
    # LD and 1/c+f LL go to a scratch file (exact copies) and are read back in slices: saves memory
    tmp=tempfile.TemporaryDirectory(dir=os.environ.get('OUT'));del S,tb;R=L;R-=LD;del L;LL[I,I]+=1/c;LD.tofile(tmp.name+'/LD');LL.tofile(tmp.name+'/LL');del LD,buf
    H=sl.cholesky(LL.T,overwrite_a=True,check_finite=False);del LL;rows=lambda nm,t:np.fromfile(tmp.name+'/'+nm,count=(t.stop-t.start)*n,offset=8*n*t.start).reshape(-1,n);X=np.array(R,order='F');X=sl.solve_triangular(H,X,trans='T',overwrite_b=True,check_finite=False);X=sl.solve_triangular(H,X,overwrite_b=True,check_finite=False);del H
    # for this matrix X (any X is allowed): K + X^T(2R - (1/c+f LL)X), symmetrised, is a lower bound of the form after minimising over the tail.
    # M^ = CD^ + X^T CL^ with the computed couplings; f|M^|^2 = tr(f DD)+2 sum X.(f LD)+sum X.(f LL X)
    x=ST*np.array([math.sqrt(float(X[i]@X[i])) for i in range(n)]);nX=np.linalg.norm(x)*ST;Rr=ST*np.array([math.sqrt(float(R[i]@R[i])) for i in range(n)]);t2=0.;bl=[slice(i,min(n,i+128)) for i in range(0,n,128)]
    t1=0.
    for t in bl:
        h=np.zeros((t.stop-t.start,n));lt=rows('LL',t);t1+=float((X[t]*rows('LD',t)).sum())
        for b in bl: h+=lt[:,b]@X[b]
        t2+=float((X[t]*h).sum());R[t]=2*R[t]-h
    for t in bl:
        for b in bl: K[t]+=X[b][:,t].T@R[b]
    del R;xc=float(x@cl)*ST;xr=min(nX*np.linalg.norm(rho),float(x@rho))*ST;xl=min(nX*np.linalg.norm(lr),float(x@lr))*ST;pth=g_(st[1]+st[2]+10);gp=g_(128+2*len(bl)+20);es=fac*pth*(xc+ncd)**2*ST
    trS=trD+2*t1+t2-(nX/ST**2)**2/c*(1-1e-9)+2*es+gp*(xc*(xc+ncd)+nX*nX/c)*4+1e-9*nX*nX/c;e=GA*ST*(xr+sg_);prod=fac*xc*xc+nX*nX/c
    parts=dict(K0=eK,L=2*(GA*xl+nX*eg),couplings=2*math.sqrt(max(trS,0.)*fac)*e+fac*e*e,gram_sums=es,products=3*gp*(2*float(x@Rr)*ST+prod)*ST,sums=gp*nK)
    err=sum(parts.values())*ST;tmp.cleanup();say('  P2 error bounds: '+', '.join('%s %.1e'%t for t in parts.items())+'; total %.2e (|X| %.3g, sum |X_i||C_i| %.3g, f|M|^2 %.4g)'%(err,nX,xc,trS))
    for i in range(0,n,150): y=.5*(K[i:i+150,i:]+K[i:,i:i+150].T);K[i:i+150,i:]=y;K[i:,i:i+150]=y.T
    del X;lm=sl.eigh(np.asfortranarray(K),eigvals_only=True,subset_by_index=[0,1],overwrite_a=True,check_finite=False);sh=err+2.1*g_(n+2)*abs(np.diag(K)).sum();say('  P2 floating point, before the shift: smallest eigenvalues %.6f %.6f; shift %.2e; room %.6f'%(lm[0],lm[1],sh,lm[0]-sh));K[I,I]-=sh
    try: sl.cholesky(K,overwrite_a=True,lower=True);ok=True
    except sl.LinAlgError: ok=False
    say('RESULT P2 operator%s %s: kappa %.4g c %g block %d shift %.2e (|X| %.3g) %.0fs mem %.0f'%(' CONTROL '+ctl if ctl else '','OK' if ok else 'FAIL',kap,c,n,sh,nX,time.time()-T0,mem()));return ok
if __name__=='__main__':
    cfg=json.load(open(sys.argv[1]));kap,c,ratio,pad=[float(t) for t in sys.argv[2:6]];operator(cfg,kap,c,ratio,int(pad),sys.argv[6] if len(sys.argv)>6 else '')
