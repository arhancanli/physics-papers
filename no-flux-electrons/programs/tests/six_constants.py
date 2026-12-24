# Constants and sum of Appendix A by another route, double precision: Gauss quadrature in the slot, power iteration for the norms, own lattice sum.
# usage: six_constants.py   prints the constants at t = U/8 and the largest a per unit of theta (theta_1 = 0.05) for other t/U and slot lengths.
import numpy as np, sys
from numpy.linalg import eigh,norm,svd
def ops():
    n=6; sz=np.diag([1.,-1.]); s=np.array([[0,1.],[0,0]]); I=np.eye(2); c=[]
    for j in range(n):
        m=np.eye(1)
        for i in range(n): m=np.kron(m, sz if i<j else s if i==j else I)
        c.append(m)
    return c
C=ops()            # order: (site,spin) -> 2*site+spin
def block(t):
    k=np.zeros((64,64)); nn=[c.T@c for c in C]
    for s in (0,1):
        for (i,j,v) in ((0,1,-t),(0,2,t)):
            h=C[2*i+s].T@C[2*j+s]; k+=v*(h+h.T)
    for i in range(3): k-= (nn[2*i]-.5*np.eye(64))@(nn[2*i+1]-.5*np.eye(64))
    N=sum(nn); a=[2*C[s]+C[2+s]+C[4+s] for s in (0,1)]
    # joint eigenbasis with N and Sz: add tiny commuting perturbation-free: diagonalise in sectors
    Sz=.5*sum(nn[2*i]-nn[2*i+1] for i in range(3))
    E=np.zeros(64); V=np.zeros((64,64)); p=0; NN=[];
    lab=np.stack([np.diag(N),np.diag(Sz)],1)
    for l in sorted(set(map(tuple,lab))):
        idx=np.where((lab==l).all(1))[0]; e,v=eigh(k[np.ix_(idx,idx)])
        E[p:p+len(idx)]=e; V[idx,p:p+len(idx)]=v; NN+= [l]*len(idx); p+=len(idx)
    E-=E.min(); o=np.argsort(E,kind='stable'); E=E[o]; V=V[:,o]; NN=[NN[i] for i in o]
    A=[V.T@x@V for x in a]
    return E,A,NN
def data(t,verbose=False):
    E,A,NN=block(t)
    assert E[1]<1e-9 and E[2]>1e-6, (t,E[:4])
    g=E[2]; odd=np.array([int(n[0])%2 for n in NN])
    im=0 if NN[0][0]==2 else 1; ip=1-im
    # rho_{ud}(u)=<f-|a_u e^{-uk} a_d|f+>
    r=A[0][im,:]*A[1][:,ip]; ks=np.where(abs(r)>1e-13)[0]
    J0=4*sum(r[i]*r[j]/(E[i]+E[j]) for i in ks for j in ks)
    # xi: P a*_s e^{-uk} a_s P = m + 2 xi S3
    xp=A[0][:,ip]**2; xm=A[0][:,im]**2; d=(xp-xm)/2
    kd=np.where(abs(d)>1e-13)[0]
    al=16/J0*sum(d[i]*d[j]/(E[i]+E[j]) for i in kd for j in kd)
    return dict(t=t,E=E,A=A,NN=NN,g=g,eodd=E[odd==1].min(),J0=J0,al=al,r=r,ks=ks,im=im,ip=ip,odd=odd)
def rho(D,u): return np.sum(D['r'][D['ks']]*np.exp(-np.outer(np.atleast_1d(u),D['E'][D['ks']])),1)
def bond_norm(D,s,it=60):   # exact ||T_b(s)|| by power iteration, field gauged away
    E,A=D['E'],D['A']; par=np.where(D['odd']==1,-1.,1.); ev=np.exp(s*(E[:,None]-E[None,:]))
    As=[a*ev for a in A]; Ads=[a.T*ev for a in A]
    # a*_x a_y -> (a* Pi) x a on tensor: acting on Psi: X Psi Y^T
    L=[(X*par[None,:],Y) for X,Y in zip(Ads,As)]+[(-(X*par[None,:]),Y) for X,Y in zip(As,Ads)]
    rng=np.random.default_rng(1); P=rng.normal(size=(64,64)); 
    for _ in range(it):
        Q=sum(X@P@Y.T for X,Y in L); P2=sum(X.T@Q@Y for X,Y in L); nr=norm(P2); P=P2/nr
    return np.sqrt(nr)
# lattice: l distribution
n=48; p=(np.arange(n)+.5)*2*np.pi/n; c=2-2*np.cos(p); l3=(c[:,None,None]+c[None,:,None]+c[None,None,:]).ravel()
def u0(x,th=0.): M=1-x*l3; return np.mean(M**2/l3/(1-th*M**2))+ (0.25273100985866-np.mean(1/l3))/(1-th)
def star(om,nu):   # max of om*hop - nu*S3S3 over six neighbours
    if om<=1e-12: return 1.5*nu
    al=nu/(2*om); return max(.5*om*max(al+np.sqrt(al**2*(2*m+1)**2+12-m*(m+1)) for m in (0,1,2)),1.5*nu)
import numpy as np, itertools, functools
from numpy.linalg import norm,eigvalsh
from math import factorial as fac, log, sqrt, exp, pi
BETA=0.25273100985866
# ---------- chains of bonds on Z^3
def chains(nmax):
    dirs=[(1,0,0),(0,1,0),(0,0,1)]
    def bondsat(p):
        for d in dirs:
            q=tuple(a+b for a,b in zip(p,d)); yield (p,q)
            q=tuple(a-b for a,b in zip(p,d)); yield (q,p)
    o=(0,0,0); lev=[((o,d),) for d in dirs]; N={0:3*2}; closed={}
    cur=lev
    for n in range(1,nmax+1):
        nx=[]
        for c in cur:
            pts={p for b in c for p in b}
            for b in {b for p in pts for b in bondsat(p)}: nx.append(c+(b,))
        N[n]=sum(len({p for b in c for p in b}) for c in nx)
        def isc(c):
            par={}
            for b in c:
                for p in b: par[p]=par.get(p,0)^1
            return not any(par.values())
        cl=[len({p for b in c for p in b}) for c in nx if isc(c)]
        closed[n]=(sum(cl),sum(v*v for v in cl))      # sum |Z| and sum |Z|^2 (weight 2|Z| of the generator)
        if n==2:
            cnt={}
            for c in nx:
                pr={}
                for b in c:
                    for q in b: pr[q]=pr.get(q,0)^1
                od=[q for q in pr if pr[q]]
                for u in od:
                    for v in od:
                        if u!=v: k=tuple(b-a for a,b in zip(u,v)); cnt[k]=cnt.get(k,0)+1
            global NPAIR; NPAIR=max(cnt.values())
        cur=nx
    return N,closed
NPAIR=0
NCH,CLO=chains(3)
def Hbar(n,y):   # sum of norms of the terms of order n+1 of the dressed Hamiltonian at one block
    cnt=NCH[n] if n in NCH else (n+2)*3*float(np.prod([5.*j+6 for j in range(1,n+1)]))
    return cnt*12*(2*y)**n/fac(n)
@functools.lru_cache(None)
def blk(t):
    D=data(t); E,A=D['E'],D['A']; par=np.where(D['odd']==1,-1.,1.); K=[D['im'],D['ip']]
    ev=(D['odd']==0)&(E>1e-9); od=D['odd']==1
    L=[(X.T*par[None,:],X) for X in A]+[(-(X*par[None,:]),X.T) for X in A]   # T = sum X (x) Y
    D['tauP']=0
    # T P_o : T restricted to second block in kernel
    G=sum(np.kron(X1.T@X2,(Y1.T@Y2)[np.ix_(K,K)]) for X1,Y1 in L for X2,Y2 in L); D['tauP']=sqrt(eigvalsh((G+G.T)/2)[-1])
    inv=1/np.maximum(E[:,None]+E[None,:],1e-9)
    TP=np.array([sum(np.outer(X[:,i],Y[:,j]) for X,Y in L) for i in K for j in K])   # 4x64x64
    yP=-TP*inv; yP[:,~od,:]=0
    D['y']=norm(yP.reshape(4,-1),2)
    Z=sum(np.einsum('ab,ibc,dc->iad',X,yP,Y) for X,Y in L)      # T_b y_b P
    pe=lambda m:norm((Z*m[None]).reshape(4,-1),2)
    kr=np.zeros(64,bool); kr[K]=True
    D['ne']=pe(ev[:,None]&kr[None,:]); D['nee']=pe(ev[:,None]&ev[None,:]); D['nE']=pe(ev[:,None]&np.ones(64,bool)[None,:])
    # three blocks o'=1,z=2,o=3
    yy=yP.reshape(2,2,64,64)
    V=np.zeros((2,2,2,64,64,64))
    for X,Y in L:
        V+=np.einsum('qs,ijps,rk->ijkpqr',X,yy,Y[:,K],optimize=True)     # T_23 y_12
        V+=np.einsum('pi,qs,jksr->ijkpqr',X[:,K],Y,yy,optimize=True)     # T_12 y_23
    D['ns']=norm(V.reshape(8,-1),2); D['nsE']=norm((V*ev[None,None,None,None,:,None]).reshape(8,-1),2)
    D['eo']=E[od].min(); D['ge']=E[ev].min()
    return D
@functools.lru_cache(None)
def slot(t,ell,ng=48):
    D=blk(t); E,A=D['E'],D['A']; x,w0=np.polynomial.legendre.leggauss(ng); tt=x*ell/2; w1=w0*ell/2
    rh=rho(D,np.abs(tt[:,None]-tt[None,:]).ravel()).reshape(ng,ng); WW=np.outer(w1,w1)
    al=np.array([norm(A[0]*np.exp(s*(E[:,None]-E[None,:])),2) for s in tt])
    sg=np.linspace(0,ell/2,17); tb=np.array([bond_norm(D,s,40) for s in sg])
    from scipy.interpolate import CubicSpline
    I=CubicSpline(sg,tb).antiderivative()(np.abs(tt))
    C=[1]; 
    for j in range(1,30): C.append(C[-1]*(5*j+1)/j)
    S=dict(kap=np.sum(WW*rh**2)*2,Im=float(CubicSpline(sg,tb).antiderivative()(ell/2)))
    W=WW*np.abs(rh)*np.outer(al,al)
    S['d']=[sum(C[i]*C[n-i]*np.sum(W*np.outer((2*I)**i,(2*I)**(n-i))) for i in range(n+1)) for n in range(13)]
    S['d2pp']=np.sum(W*12*(I[:,None]+I[None,:])**2)
    Aev=[[a*np.exp(s*(E[:,None]-E[None,:])) for s in tt] for a in A]; M=np.zeros((64,64))
    # triangle integral with proper nodes: t'=-l/2+(t+l/2)*(x+1)/2
    for i in range(ng):
        tp=-ell/2+(tt[i]+ell/2)*(x+1)/2; wp=w0*(tt[i]+ell/2)/2; r=rho(D,tt[i]-tp)
        B0=sum(wp[j]*r[j]*np.exp(tp[j]*(E[:,None]-E[None,:])) for j in range(ng))
        M+=w1[i]*(Aev[0][i]@(A[1]*B0)-Aev[1][i]@(A[0]*B0))
    M/=M[D['im'],D['ip']]; P=np.zeros(64); P[[D['im'],D['ip']]]=1; Q=1-P
    S['n0']=norm(M,2); S['cL']=norm(Q[:,None]*M,2); S['cR']=norm(P[:,None]*M*Q[None,:],2); S['pp']=M[np.ix_([D['im'],D['ip']],[D['im'],D['ip']])]
    kr=P>0; ev=(D['odd']==0)&~kr; od=D['odd']==1
    S['cLE']=norm(M[ev],2); S['cO']=norm(M[np.ix_(od,od)],2); S['z0']=S['kap']/(ell*D['J0'])
    return S
def sorted_error(S,lam):
    """E_sl of the sorted exponential; returns (Esl, d=sup||D_x||, info)"""
    kap=S['kap']; q=12*lam*S['Im']; d=[S['d'][n]*lam**n for n in range(13)]; tail=lambda u,p:sum(S['d'][0]*(n+1)**(1+p)*q**n*u**(n+1) for n in range(13,60))
    A=lambda u:2*lam*(sum(d[n]*u**(n+1) for n in range(13))+tail(u,0)); B1=lambda u:2*lam*(sum((n+1)*d[n]*u**(n+1) for n in range(1,13))+tail(u,1)); B0=lambda u:B1(u)+2*lam*d[0]*u
    if q*4>=.9: return None
    dn=A(1.)/2; vs=48*dn/kap
    def Phi(v,u):
        k1=2*lam*d[0]*v; f=v*exp(v*B1(1.)); P=0.
        for _ in range(200):
            P2=f*B1(u*exp(k1)*(1+P)); 
            if P2>1: return 9.
            if abs(P2-P)<1e-15: break
            P=P2
        return (exp(k1)-1)*u+P*1.000001
    a=.1; w=exp(a); rq=1.
    for _ in range(100): rq=1/(1-Phi(vs,w*rq)/rq)
    ce=1/(1-vs*B0(w)/w/a)
    f=Phi(vs,w); S2=2*lam/vs*(sum(d[n]*w**(n+1)*((1+f)**(n+1)-1) for n in range(13))+tail(w*(1+f),0)/1)
    u=w*rq; P=max(.5*A(2*u*(1+Phi(vs,2*u))),Phi(2*vs,u)/(2*vs))
    return .5*ce*(S2+P*P),dn,(vs,rq,ce,S2,P)
def rare(D,lam):
    y=D['y']; H=[0]+[Hbar(n,y)*lam**(n+1) for n in range(1,12)]; hs=2*sum(H[1:]); h3=sum(H[2:])
    ns,nsE=D['ns'],D['nsE']; Po=sqrt(54)*ns; Pe=sqrt(15*nsE**2+36*D['nE']**2)
    # r_o(eo-hs) <= 2[lam(6 tauP (ro+re)+72 re)+lam^2 Po+5 H2 (ro+re)+h3];  r_e(ge-hs) <= 2[72 lam ro+lam^2 Pe+5H2(ro+re)+h3]
    M=np.array([[D['eo']-hs-12*lam*D['tauP']-10*H[1], -12*lam*D['tauP']-144*lam-10*H[1]],[-144*lam-10*H[1], D['ge']-hs-10*H[1]]])
    v=np.array([2*(lam**2*Po+h3),2*(lam**2*Pe+h3)]); 
    if np.linalg.det(M)<=0 or M[0,0]<=0: return 9,9,9
    ro,re=np.linalg.solve(M,v); r=ro+re
    b=lambda x:2*(lam*(120*(x+ro)+max(24*(x+ro),12*sqrt(2)*re))+2*ns*lam**2+2*H[1]*ro+2*H[1]*2*r+lam**3*NPAIR*12*(2*y)**2/2+2*H[2]*2*r+2*sum(H[3:]))/(2*D['eo']-2*hs)
    roo=ro
    for _ in range(200): roo=min(roo,b(roo))
    return ro,re,roo
def ubar(x,th): M=1-x*l3; return np.mean(M**2/l3/(1-th*M**2))+(BETA-np.mean(1/l3))/(1-th)
def total(t,ell,lam,x,s,th1,verbose=False,L=None):
    D=blk(t); S=slot(t,ell); al=D['al']; J0=D['J0']; se=sorted_error(S,lam)
    if se is None: return -9
    e=24*se[0]/S['kap']; z=S['z0']/(1+e); ro,re,roo=rare(D,lam); r=sqrt(ro*ro+re*re)
    if r>.1: return -9
    c1=x; c0=1-6*x; m2=c0*c0+6*c1*c1; Xm=th1*s*6*m2; psi=log(1+Xm)/Xm; v=sqrt(1+Xm); fr=(v-1)/(v*(v+1))
    om=s*c0*c0-2*z*c0*c1
    if om<0: return -9
    nu=4*s*c0*c1+2*al*s*c0*c0+24*z*th1*s*c0**2*c1**2; g_=s*c0*c1
    xs,ws=np.polynomial.legendre.leggauss(6); tI=sum(w*th1/2*ubar(x,th1*(1+a)/2) for a,w in zip(xs,ws))
    T={}
    T['gain']=.5*z*c0*c0*(1-r*r)*th1*psi; T['noise']=-z/(8*s)*tI; T['star']=-th1*star(om,nu); T['star2']=-6*th1*s*c1*c1*star(1,2*al)
    T['unequal']=-3*th1*s*m2*fr; T['g2']=-72*g_**2*th1**2*(1+z*12*g_*th1/(3*s)); T['alpha']=-6*al*th1*g_-1.5*al*Xm*th1*s*m2
    Y2=2*(1-sqrt(1-th1)); sig=S['kap']/2; Dn=[S['d'][n]/sig*lam**n for n in range(13)]; Dn2=[S['n0']]+Dn[1:]; yy=2*D['y']*lam
    def rhoN(N): return Dn[N]+sum((Dn2[n])*np.prod([5*(n+j)+1 for j in range(1,N-n+1)])*yy**(N-n)/fac(N-n) for n in range(N))
    pp2=lam**2*S['d2pp']/sig+Dn[1]*yy+S['n0']*3*yy**2
    T['E1pp']=-z*Y2*(pp2+sum(rhoN(N) for N in range(4,13)))/sqrt(2)
    T['E1Q']=-z*Y2*(sqrt((S['cLE']*re)**2+(S['cO']*ro)**2+(S['cR']*re)**2)*(1+.5*m2)+r*sum(rhoN(N)*(sqrt(2*(N+1))+2*m2*(N+1)**1.5) for N in (1,2,3)))
    K=.5*lam**2*J0; y=D['y']; Hb=lambda n:Hbar(n,y)*lam**(n+1); G=th1*s*m2/K
    T['d1']=-G*288*lam*(2*sqrt(2)*ro*re+2*ro*ro)
    T['d2oo']=-G*225*D['ns']*lam**2*roo; T['d2ee']=-G*12*re*lam**2*(4.25*D['ne']+.75*D['nee']); T['d2qq']=-G*6*3*Hb(1)*r*r
    T['d3']=-G*8*Hb(2)*(2*ro+4*r*r)
    T['d4']=-G*(2*CLO[3][1]*12*(2*y)**3/6*lam**4+10*Hb(3)*(2*ro+5*r*r)); T['d5']=-G*(12*Hb(4)*(2*ro+6*r*r)+sum(2*(n+2)*Hb(n) for n in range(5,12)))
    a=sum(T.values())
    if verbose: print('t=%g ell=%g lam=%.2e x=%.3f s=%.3f th1=%.2f a=%.5f zeta=%.4f e=%.2e ro=%.2e re=%.2e roo=%.2e'%(t,ell,lam,x,s,th1,a,z,e,ro,re,roo)); print('  '+' '.join('%s=%.5f'%(k,v) for k,v in T.items())); print('  slot info',se[1:])
    return a
if __name__=='__main__':
    from scipy.optimize import minimize
    D=blk(.125); S=slot(.125,4.); print('t = 1/8: J_0 = %.6f alpha = %.6f g = %.6f e_o = %.6f zeta_0 = %.6f I = %.3f'%(D['J0'],D['al'],D['ge'],D['eo'],S['z0'],S['Im']))
    print('   n = %.4f n_E = %.4f n_O = %.4f n_P = %.4f y = %.4f s = %.3f s_E = %.3f s_1 = %.3f s_2 = %.3f s_3 = %.3f s_P = %.4f d_0 = %.1f d_1 = %.4g d_pp = %.4g'%(S['n0'],S['cLE'],S['cO'],S['cR'],D['y'],D['ns'],D['nsE'],D['ne'],D['nee'],D['nE'],D['tauP'],S['d'][0],S['d'][1],S['d2pp']))
    def best(t,ell,lam,th):
        f=lambda p:-total(t,ell,lam,p[0]/100,p[1]/10,th)/th
        o=min((minimize(f,x,method='Nelder-Mead',options=dict(xatol=1e-3,fatol=1e-6)) for x in ((4.5,1.35),(5,1.5))),key=lambda o:o.fun); return -o.fun
    for t in (.09,.125,.14): print('t = %.3f ell = 4.2 a/theta_1 at lambda = 1e-4: %.4f'%(t,best(t,4.2,1e-4,.05)),flush=True)
    import resource; print('RESULT six_constants done, memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
