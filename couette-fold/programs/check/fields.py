"""Check program in floating point, no error bounds, no import from the folders one and two. Matrix-free: products on a grid by FFT, y>0 only (inversion symmetry).
Symmetric fields: pol v=(phi' X'Z/k^2, phi XZ, phi' XZ'/k^2), tor (psi XZ'/k,0,-psi X'Z/k), (0,0): (psi,0,0); phi''=psi'=sqrt(j+1/2)P_j. Norm |v|^2 = avg_xz int |grad v|^2.
modes: data A|B|C : sizes of the stored fields; l2 ; fold L N J : own Newton solution of the fold; branch L N J : the two branches. Fields are cut to (l/(L+.5))^3+(n/(N+.5))^3+(j/(J+.5))^3<=1."""
import numpy as np, math, sys, time, os, resource
al,ga=1.14,2.5;T0=time.time();LIM=float(os.environ.get('LIM','1000'))
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
    if m>LIM: print('STOP memory',m,flush=True);os._exit(3)
    return m
def say(*a): print(*a,'[%.0fs %.0fMB]'%(time.time()-T0,mem()),flush=True)
def types(ty,l,n,p):        # p = parity of j ; (X,Z), 0 cos 1 sin
    if l+n==0: return (0,0) if ty==1 and p==0 else None
    odd=(l+n)%2
    if ty==0: Z=odd;X=(1+p+Z)%2
    else: Z=1-odd;X=((p+1)%2+Z)%2
    return None if (X and l==0) or (Z and n==0) else (X,Z)
def tables(jm,y):           # F[lev][j,q], lev 0,1,2 phi,phi',phi''; 3,4 psi,psi'
    P=np.zeros((jm+3,len(y)));P[0]=1;P[1]=y
    for j in range(1,jm+2): P[j+1]=((2*j+1)*y*P[j]-j*P[j-1])/(j+1)
    j=np.arange(jm+1)[:,None];s=np.sqrt(j+.5);F=np.zeros((5,jm+1,len(y)));F[4]=s*P[:jm+1];F[4,0]=0
    F[3,1:]=(s*1.)[1:]*(P[2:jm+2]-P[0:jm])/(2*j[1:]+1);F[2]=F[4];F[1]=F[3];F[2,:2]=0;F[1,:2]=0;i=j[2:];F[0,2:]=s[2:]/(2*i+1)*((P[4:jm+3]-P[2:jm+1])/(2*i+3)-(P[2:jm+1]-P[:jm-1])/(2*i-1));return F
class Sp:                   # fields up to (L,N,J) , test functions up to (LT,NT,jt)
    def __init__(S,L,N,J,LT,NT,jt,nx,nz,deg,y=None):
        S.L,S.N,S.J,S.LT,S.NT,S.jt,S.nx,S.nz=L,N,J,LT,NT,jt,nx,nz;S.ph=None
        if y is None: Q=deg//2+1;Q+=Q%2;t,w=np.polynomial.legendre.leggauss(Q);S.y=t[Q//2:];S.w=2*w[Q//2:]
        else: S.y=y
        S.F=tables(max(jt,J),S.y);lm,nm=max(L,LT),max(N,NT);S.c={}
        for ty in (0,1):
            for p in (0,1):
                a=np.zeros((lm+1,nm+1),complex);b=a.copy()
                for l in range(lm+1):
                    for n in range(nm+1):
                        t=types(ty,l,n,p)
                        if t: cz=1. if n==0 else (.5 if t[1]==0 else -.5j);cx=1. if l==0 else (.5 if t[0]==0 else -.5j);a[l,n]=cx*cz;b[l,n]=np.conj(cx)*cz if l else 0
                S.c[ty,p]=(a,b)
        l,n=np.arange(lm+1)[:,None],np.arange(nm+1)[None,:];S.a=al*l*np.ones_like(n);S.b=ga*n*np.ones_like(l);S.k2=S.a**2+S.b**2;S.i2=np.where(S.k2>0,1/np.where(S.k2>0,S.k2,1),0);S.i1=np.sqrt(S.i2);S.mu=(1.+(l>0))*(1.+(n>0))
    def phys(S,X,c,lam=False,grad=True):
        L,N=S.L,S.N;q=(slice(0,L+1),slice(0,N+1));nc=len(S.y[c]);out=[];nf=S.nz//2+1
        prof=[[[np.tensordot(S.F[lv][p:S.J+1:2,c].T,X[ty][:,:,p:S.J+1:2],(1,2)) for p in (0,1)] for lv in ((0,1,2) if ty==0 else (3,4))] for ty in (0,1)]
        def vel(d):         # d = 0: velocity, 1: y-derivative ; half spectrum (nc,3,nx,nf)
            B=np.zeros((nc,3,S.nx,nf),complex)
            for s in (0,1):
                h=lambda ty,lv:sum(S.c[ty,p][s][q]*prof[ty][lv][p] for p in (0,1));sg=1 if s==0 else -1;A=1j*sg*S.a[q];Bz=1j*S.b[q];H0,H1,T=h(0,d),h(0,d+1),h(1,d);u=A*S.i2[q]*H1+Bz*S.i1[q]*T;u[:,0,0]+=T[:,0,0];w=Bz*S.i2[q]*H1-A*S.i1[q]*T
                if s==0: B[:,0,:L+1,:N+1],B[:,1,:L+1,:N+1],B[:,2,:L+1,:N+1]=u,H0,w
                elif L: B[:,0,-L:,:N+1],B[:,1,-L:,:N+1],B[:,2,-L:,:N+1]=u[:,:0:-1],H0[:,:0:-1],w[:,:0:-1]
            if S.ph is not None: B*=S.ph
            return B
        f=lambda B:np.fft.irfft2(B,s=(S.nx,S.nz),axes=(-2,-1))*(S.nx*S.nz);V0=vel(0);V=f(V0)
        if lam: V[:,0]+=S.y[c][:,None,None]
        if not grad: return V,None
        G=np.empty((nc,3)+V.shape[1:]);kx=np.zeros(S.nx);kx[:L+1]=np.arange(L+1)
        if L: kx[-L:]=-np.arange(L,0,-1)
        G[:,0]=f(V0*(1j*al*kx)[:,None]);G[:,2]=f(V0*(1j*ga*np.arange(nf)));del V0;G[:,1]=f(vel(1))
        if lam: G[:,1,0]+=1
        return V,G
    def proj(S,f,c,g):      # adds int f.e to g[ty,l,n,j]
        L,N=S.LT,S.NT;q=(slice(0,L+1),slice(0,N+1));h=np.fft.rfft2(f,axes=(-2,-1))[:,:,:L+1,:N+1]/(S.nx*S.nz);w=S.w[c][:,None,None]*S.mu[q];A,Bz,i2,i1=1j*S.a[q],1j*S.b[q],S.i2[q],S.i1[q];r1=(-A*h[:,0]-Bz*h[:,2])*i2*w;r0=h[:,1]*w;t=(-Bz*h[:,0]+A*h[:,2])*i1*w;t[:,0,0]+=h[:,0,0,0]*w[:,0,0]
        for p in (0,1):
            C=np.conj(S.c[0,p][0][q]);D=np.conj(S.c[1,p][0][q]);g[0][:,:,p::2]+=np.tensordot((C*r1).real,S.F[1][p:S.jt+1:2,c],(0,1))+np.tensordot((C*r0).real,S.F[0][p:S.jt+1:2,c],(0,1));g[1][:,:,p::2]+=np.tensordot((D*t).real,S.F[3][p:S.jt+1:2,c],(0,1))
    def gram(S,p,js):       # lists of base matrices for one parity
        f=lambda k:(S.F[k][js]*S.w)@S.F[k][js].T;return f(1),f(0),f(3)
def Gm(ty,k2,mu,E,B): return (E/k2+2*B[0]+k2*B[1])/mu if ty==0 else (E+k2*B[2])/mu
def load(path,keys,J=None):
    d=np.load(path);p=d['p'];L,N,JJ=[int(t) for t in p[3:6]];pw=p[6];idx=[];o={}
    for l in range(L+1):
        for n in range(N+1):
            for ty in (0,1):
                for j in range(2-ty,JJ+2-ty):
                    if types(ty,l,n,j%2) and (l/(L+.5))**pw+(n/(N+.5))**pw+(j/(JJ+.5))**pw<=1: idx.append((ty,l,n,j))
    idx=np.array(idx)
    for k in keys: x=d[k];assert len(x)==len(idx);X=np.zeros((2,L+1,N+1,JJ+2));X[tuple(idx.T)]=x;o[k]=X
    return float(p[2]),(L,N,JJ+1),o
def fit(X,L,N,J): Y=np.zeros((2,L+1,N+1,J+1));a,b,c=min(L+1,X.shape[1]),min(N+1,X.shape[2]),min(J+1,X.shape[3]);Y[:,:a,:b,:c]=X[:,:a,:b,:c];return Y
def cut(X,c):
    l,n,j=np.ogrid[:X.shape[1],:X.shape[2],:X.shape[3]];m=(l/(c[0]+.5))**3+(n/(c[1]+.5))**3+(j/(c[2]+.5))**3<=1;return X*m
H=os.path.join(os.path.dirname(os.path.abspath(__file__)),'..','..','data','')
def data(part):
    R0,(L,N,J),o=load(H+'fold.npz',('x','q','psi'));u,q,s=o['x'],o['q'],o['psi'];jt=2*J+16;S=Sp(L,N,J,2*L,2*N,jt,4*L+2,4*N+2,2*(jt+3));say('unknowns %d, y points %d, grid %d x %d'%(sum(int((o['x']!=0).sum()) for _ in (0,)),len(S.y),S.nx,S.nz))
    g={k:np.zeros((2,2*L+1,2*N+1,jt+1)) for k in dict(A=('F0','a'),C=('b',),B=('qq','m'))[part]};sq=su=0.;ul=cut(u,(15,23,50))
    for i in range(0,len(S.y),2):
        c=slice(i,i+2);P,GP=S.phys(s,c)
        if part!='B': W,GW=S.phys(u,c,True)
        if part=='A': S.proj(R0*np.einsum('ydab,ydiab->yiab',W,GW),c,g['F0'])
        V,GV=S.phys(q,c);sq=max(sq,(V**2).sum(1).max())
        if part=='A': S.proj(R0*(np.einsum('ydab,ydiab->yiab',W,GV)+np.einsum('ydab,ydiab->yiab',V,GW)),c,g['a'])
        elif part=='C': S.proj(R0*(np.einsum('yiab,ydiab->ydab',P,GW)-np.einsum('ydab,ydiab->yiab',W,GP)),c,g['b'])
        else: S.proj(R0*np.einsum('ydab,ydiab->yiab',V,GV),c,g['qq']);S.proj(R0*(np.einsum('yiab,ydiab->ydab',P,GV)-np.einsum('ydab,ydiab->yiab',V,GP)),c,g['m'])
        del GV,GP;V,_=S.phys(u-ul,c,grad=False);su=max(su,(V**2).sum(1).max())
    say('products done');X=dict(u=u,q=q,s=s);z0=lambda A,l,n,js,ty:np.append(A[ty,l,n],np.zeros(jt+1))[js] if l<=L and n<=N else np.zeros(len(js));ip={};nr={k:0. for k in g};x3=0.
    B=[S.gram(p,np.arange(p,jt+1,2)) for p in (0,1)];lin={'F0':'u','a':'q','b':'s'};pr={k:0. for k in (dict(A=(('F0','s'),('a','s')),C=(('b','q'),),B=(('qq','s'),('m','q')))[part])};hi=dict(du=0.,dq=0.,ul=0.);D=dict(du=u-ul,dq=q-cut(q,(15,23,50)),ul=ul)
    for ty in (0,1):
        for p in (0,1):
            js=np.arange(p,jt+1,2);ok=js>=2-ty;js=js[ok];Bp=[b[np.ix_(ok,ok)] for b in B[p]];E=np.eye(len(js))
            for l in range(2*L+1):
                for n in range(2*N+1):
                    if not types(ty,l,n,p): continue
                    G=Gm(ty,S.k2[l,n],S.mu[l,n],E,Bp);v={k:z0(X[k],l,n,js,ty) for k in X}
                    for a in 'uqs':
                        for b in 'uqs':
                            if a<=b: ip[a+b]=ip.get(a+b,0.)+v[a]@G@v[b]
                    if l: x3+=v['u']@G@v['u']
                    for k in hi: z=z0(D[k],l,n,js,ty);hi[k]+=z@G@z
                    M=np.stack([g[k][ty,l,n,js]+(G@v[lin[k]] if k in lin else 0) for k in g],1);K=np.linalg.solve(G,M)
                    for i,k in enumerate(g):
                        nr[k]+=M[:,i]@K[:,i]
                        for (a,b) in pr:
                            if a==k: pr[a,b]+=M[:,i]@v[b]
    say('dual norms: '+' '.join('|%s| %.6e'%(k,math.sqrt(nr[k])) for k in g)+' (F0 residual, a=Lq, b=L*psi, qq=R0 b(q,q), m=R0 psi.B(q,.))');say('values: '+' '.join('<%s,%s> %.10g'%(a,b,x) for (a,b),x in pr.items())+' (F0,s: psi of the residual; qq,s: gamma; m,q: must be 2 gamma)')
    say('|u0| %.9f |q| %.9f |psi| %.9f <psi,u0> %.9f <psi,q> %.9f <q,u0> %.6f x-part %.6f'%(ip['uu']**.5,ip['qq']**.5,ip['ss']**.5,ip['su'],ip['qs'],ip['qu'],x3**.5))
    say('grid maxima: sup|q| %.4f sup|u0-u_l| %.3e ; |u0-u_l| %.3e |q-q_l| %.3e |u_l| %.6f'%(sq**.5,su**.5,hi['du']**.5,hi['dq']**.5,hi['ul']**.5))
    if part=='B': say('tau" %.6f, R" = %.4f (parameter <q,u>)'%(-2*pr['qq','s']/ip['su'],2*R0*pr['qq','s']/ip['su']))
    say('RESULT data',part)
def l2():      # (q,psi) in L2: not zero means that the eigenvalue 0 of the time-dependent linearisation is algebraically simple in the class; floating point
    R0,(L,N,J),o=load(H+'fold.npz',('x','q','psi'));S=Sp(L,N,J,L,N,J,4,4,2*J+8);r=dict(qq=0.,ss=0.,qs=0.);m={(0,1):0.,(1,0):0.,(0,0):0.}
    for ty in (0,1):
        for p in (0,1):
            js=np.arange(p,J+1,2);js=js[js>=2-ty];B=S.gram(p,js)
            for l in range(L+1):
                for n in range(N+1):
                    if types(ty,l,n,p):
                        G=((B[0]/S.k2[l,n]+B[1]) if ty==0 else B[2])/S.mu[l,n];a,b,u=o['q'][ty,l,n,js],o['psi'][ty,l,n,js],o['x'][ty,l,n,js];r['qq']+=a@G@a;r['ss']+=b@G@b;r['qs']+=a@G@b
                        if (l,n) in m: m[l,n]+=u@Gm(ty,S.k2[l,n],S.mu[l,n],np.eye(len(js)),B)@u
    say('L2: (q,psi) %.6f  |q|_2 %.6f |psi|_2 %.6f  cosine %.6f'%(r['qs'],r['qq']**.5,r['ss']**.5,r['qs']/(r['qq']*r['ss'])**.5));say('norm in V of the parts of u0 with (l,n) = '+', '.join('%s: %.6f'%(k,v**.5) for k,v in m.items()));say('RESULT l2')
class Trunc:                # Galerkin system on the index set (l/(L+.5))^3+.. <=1, V-orthonormal coordinates
    def __init__(T,L,N,J):
        nx=3*L+3;nx+=nx%2;nz=3*N+3;nz+=nz%2
        good=lambda m:next(k for k in range(m,2*m+8) if k%2==0 and max([f for f in (2,3,5,7,11,13,17,19,23,29,31) if k%f==0] or [99])<=5 and _s(k));T.S=Sp(L,N,J+1,L,N,J+1,good(nx),good(nz),3*(J+3)+2);S=T.S;T.sh=(2,L+1,N+1,J+2)
        l,n,j=np.ogrid[:L+1,:N+1,:J+2];m=(l/(L+.5))**3+(n/(N+.5))**3+(j/(J+.5))**3<=1;T.m=np.zeros(T.sh,bool);T.C={}
        for ty in (0,1):
            for p in (0,1):
                js=np.arange(p,J+2,2);B=S.gram(p,js);E=np.eye(len(js));C=np.zeros((L+1,N+1,len(js),len(js)))
                for a in range(L+1):
                    for b in range(N+1):
                        ok=np.zeros(len(js),bool)
                        if types(ty,a,b,p): ok=(js>=2-ty)&(js<J+2-ty)&m[a,b][js]
                        T.m[ty,a,b,js]=ok
                        if ok.any(): i=np.nonzero(ok)[0];G=Gm(ty,S.k2[a,b],S.mu[a,b],E,B)[np.ix_(i,i)];C[a,b][np.ix_(i,i)]=np.linalg.inv(np.linalg.cholesky(G))
                T.C[ty,p]=C
        T.n=int(T.m.sum());T.ch=[slice(i,i+4) for i in range(0,len(S.y),4)]
    def x(T,y):             # orthonormal coordinates -> coefficients
        Y=np.zeros(T.sh);Y[T.m]=y;X=np.zeros(T.sh)
        for (ty,p),C in T.C.items(): X[ty][:,:,p::2]=np.einsum('lnij,lni->lnj',C,Y[ty][:,:,p::2])
        return X
    def d(T,g):             # functional -> orthonormal coordinates
        Y=np.zeros(T.sh)
        for (ty,p),C in T.C.items(): Y[ty][:,:,p::2]=np.einsum('lnij,lnj->lni',C,g[ty][:,:,p::2])
        return Y[T.m]
    def y(T,X):             # coefficients -> orthonormal coordinates
        X=fit(X,*[k-1 for k in T.sh[1:]])*T.m;Y=np.zeros(T.sh)
        for (ty,p),C in T.C.items():
            I=np.eye(C.shape[-1]);D=C+I*(np.abs(np.einsum('lnii->lni',C))==0)[...,None,:];Y[ty][:,:,p::2]=np.linalg.solve(np.swapaxes(D,-1,-2),X[ty][:,:,p::2][...,None])[...,0]
        return Y[T.m]
    def setu(T,y): T.u=T.x(y);T.W=[T.S.phys(T.u,c,True) for c in T.ch]
    def N(T):               # N(u) at the state set by setu
        g=np.zeros(T.sh)
        for c,(W,G) in zip(T.ch,T.W): T.S.proj(np.einsum('ydab,ydiab->yiab',W,G),c,g)
        return T.d(g)
    def DN(T,v,adj=False):
        g=np.zeros(T.sh);X=T.x(v)
        for c,(W,G) in zip(T.ch,T.W):
            V,GV=T.S.phys(X,c);T.S.proj(np.einsum('yiab,ydiab->ydab',V,G)-np.einsum('ydab,ydiab->yiab',W,GV) if adj else np.einsum('ydab,ydiab->yiab',W,GV)+np.einsum('ydab,ydiab->yiab',V,G),c,g)
        return T.d(g)
def _s(k):
    for f in (2,3,5):
        while k%f==0: k//=f
    return k==1
def gmres(A,b,tol=1e-10,m=110,rs=3,x0=None):
    x=np.zeros_like(b) if x0 is None else x0.copy();nb=np.linalg.norm(b);tot=0
    for _ in range(rs):
        r=b-A(x) if x.any() else b.copy();be=np.linalg.norm(r)
        if be<=tol*nb: break
        V=np.zeros((m+1,len(b)));V[0]=r/be;Hh=np.zeros((m+1,m));k=0
        for k in range(m):
            w=A(V[k]);tot+=1
            for _ in (0,1): h=V[:k+1]@w;w-=h@V[:k+1];Hh[:k+1,k]+=h
            Hh[k+1,k]=np.linalg.norm(w);V[k+1]=w/Hh[k+1,k];e=np.zeros(k+2);e[0]=be;z,res,_,_=np.linalg.lstsq(Hh[:k+2,:k+1],e,rcond=None)
            if np.linalg.norm(Hh[:k+2,:k+1]@z-e)<=tol*nb: break
        x+=z@V[:k+1];del V
    gmres.it=tot;return x
def bord(T,R,c,rhs,rR):     # solves  (1+R DN)v + r N(u) = rhs , <c,v> = rR
    Nu=T.N();A=lambda z:np.append(z[:-1]+R*T.DN(z[:-1])+z[-1]*Nu*30,c@z[:-1]*1.);z=gmres(A,np.append(rhs,rR));return z[:-1],z[-1]*30
def fold(L,N,J,branch=False):
    T=Trunc(L,N,J);R0,_,o=load(H+'fold.npz',('x','q','psi'));y0=T.y(o['x']);q=T.y(o['q']);q/=np.linalg.norm(q);ps=T.y(o['psi']);del o;say('truncation',(L,N,J),'n',T.n,'grid',T.S.nx,T.S.nz,len(T.S.y))
    def point(s,y,R):       # solution with <q,u-u0>=s
        for it in range(9):
            T.setu(y);F=y+R*T.N();e=np.append(F,q@(y-y0)-s);r=np.linalg.norm(e)
            if r<2e-9: break
            v,d=bord(T,R,q,-F,-e[-1]);y=y+v;R+=d
        t,dR=bord(T,R,q,np.zeros(T.n),1.);say('  s %.6f R %.9f R\' %.6e |F| %.1e newton %d gmres %d |u| %.6f'%(s,R,dR,r,it,gmres.it,np.linalg.norm(y)));return y,R,t,dR
    y,R,t,dR=point(0.,y0,R0);h=1e-3;P=point(h,y+h*t,R+h*dR);M=point(-h,y-h*t,R-h*dR);R2=(P[3]-M[3])/(2*h);s1=-dR/R2;y,R,t,dR=point(s1,y+s1*t,R);kr=t/np.linalg.norm(t);T.setu(y)
    say('FOLD n %d: R* %.9f at s* %.2e, R" %.4f (from gamma: %.4f), |R(h)-R*|/h^2 %.4f %.4f ; |L t| %.1e ; angle of t to the stored q %.2e'%(T.n,R,s1,R2,2*218.029747493*.075453648/.130694,(P[1]-R)/(h-s1)**2,(M[1]-R)/(h+s1)**2,np.linalg.norm(kr+R*T.DN(kr)),np.linalg.norm(kr-q*(q@kr))))
    a=gmres(lambda z:z+R*T.DN(z,True)+(q@z)*q,q);a/=np.linalg.norm(a);say('  own left vector: |L*a| %.1e, |<a,stored psi>| %.9f'%(np.linalg.norm(a+R*T.DN(a,True)),abs(a@ps)/np.linalg.norm(ps)))
    th=2.;p=th*y;z=np.random.default_rng(1).normal(size=T.n)       # smallest singular value of L~ = L + theta u0 <q,.> by inverse iteration
    A=lambda z:z+R*T.DN(z)+p*(q@z);B=lambda z:z+R*T.DN(z,True)+q*(p@z)
    for it in range(4): z/=np.linalg.norm(z);x=gmres(B,z,1e-5);z=gmres(A,x,1e-5);sv=np.linalg.norm(z)**-.5
    say('  smallest singular value of L~ (theta 2): %.5f (the proof needs >= 0.01996)'%sv)
    if not branch: say('RESULT fold');return
    f=lambda y:(lambda X:X)(y);D=lambda y:1+y@y/2;ref=None
    pa=H+'solution_re250.npz'
    if os.path.exists(pa): ref=T.y(load(pa,('x',))[2]['x'])
    yf,Rf,tf=y,R,t
    for sg in (1,-1):
        y,R,t,dR=yf,Rf,tf,0.;s=s1;done=[]
        for st in [sg*h for h in (.01,.02,.03,.04)]+[sg*.05]*12:
            y2,R_,t_,d_=point(s+st,y+st*t,R+st*dR);say('POINT side %+d s %.6f Re %.7f drag %.7f'%(sg,s+st,R_,D(y2)))
            for Rt in (220.,250.):
                if R<Rt<=R_:
                    c=(Rt-R)/(R_-R);z=y+c*(y2-y)
                    for it in range(9):
                        T.setu(z);F=z+Rt*T.N();r=np.linalg.norm(F)
                        if r<1e-9: break
                        z=z-gmres(lambda v:v+Rt*T.DN(v),F)
                    say('BRANCH sign %+d Re %g: |F| %.1e newton %d drag %.7f |u| %.7f <q,u-u0> %.4f'%(sg,Rt,r,it,D(z),np.linalg.norm(z),q@(z-y0))+('' if ref is None or Rt<249 else ' ; distance to the stored Re 250 solution %.3e (its norm %.6f)'%(np.linalg.norm(z-ref),np.linalg.norm(ref))));done.append(Rt)
            s+=st;y,R,t,dR=y2,R_,t_,d_
            if 250. in done: break
    say('RESULT branches')
if __name__=='__main__':
    a=sys.argv
    if a[1]=='data': data(a[2])
    elif a[1]=='l2': l2()
    else: fold(*map(int,a[2:5]),branch=a[1]=='branch')
