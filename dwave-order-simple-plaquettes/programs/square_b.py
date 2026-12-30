"""PROGRAM B for two squares: site basis, both squares with all electrons, double precision with pads 1e-9; shares no code with program A.
usage: square_b.py LINK U1 U2 H        LINK = parallel or plane; H = largest half width of a box; H = 0: table in steps of 1/4
f(U)=2|X|-V=-e44-e22+2 e_a, e_a=-<T psi_a,K^{-1}T psi_a>, psi_a=(|4>|2'>-|2>|4'>)/sqrt2 (needs X<0: checked). For every box |U-U0|<=h a lower bound of f and of the gap g."""
import sys, numpy as np, itertools as it
PAD=1e-9; con=sys.argv[1]; BONDS={'parallel':[(0,0),(1,1),(2,2),(3,3)],'plane':[(1,0),(2,3)]}[con]
con4=[list(it.combinations(range(4),n)) for n in range(5)]
def one(n):                               # hopping matrix of n equal-spin fermions on the ring
    B=con4[n];ix={b:i for i,b in enumerate(B)};M=np.zeros((len(B),)*2)
    for b in B:
        for p,q in ((0,1),(1,2),(2,3),(3,0)):
            for x,y in ((p,q),(q,p)):
                if y in b and x not in b:
                    c=sorted([x]+[z for z in b if z!=y]); i=b.index(y); rest=[z for z in b if z!=y]; j=c.index(x); M[ix[tuple(c)],ix[b]]-=(-1)**(i+j)
    return M
def cmat1(n,i):                           # c_i from n to n-1 fermions
    A,B=con4[n],con4[n-1];M=np.zeros((len(B),len(A)))
    for a,b in enumerate(A):
        if i in b: M[B.index(tuple(z for z in b if z!=i)),a]=(-1)**b.index(i)
    return M
def sec(nu,nd):
    A,B=con4[nu],con4[nd]; T=np.kron(one(nu),np.eye(len(B)))+np.kron(np.eye(len(A)),one(nd)); W=np.array([len(set(a)&set(b)) for a in A for b in B],float); return T,W
SEC={(a,b):sec(a,b) for a in range(5) for b in range(5)}
def c(i,s,nu,nd):                         # up operators first, down operators carry (-1)^{nu}
    return np.kron(cmat1(nu,i),np.eye(len(con4[nd]))) if s==0 else (-1)**nu*np.kron(np.eye(len(con4[nu])),cmat1(nd,i))
def h(k,U): T,W=SEC[k]; return T+U*np.diag(W)
home={4:(2,2),2:(1,1)}
chan=[(s,g) for s in (0,1) for g in (0,1)]  # spin, R gains (1) or loses (0)
def ks(a,b,s,g): q=1 if g else -1; d=(q,0) if s==0 else (0,q); ka,kb=home[a],home[b]; return (ka[0]+d[0],ka[1]+d[1]),(kb[0]-d[0],kb[1]-d[1])
OPS={}
def ops(a,b,s,g):                         # list of (A,B): T part maps x(x)y -> -A x y^T B^T ; even states, one common ordering sign per channel: c_i on R then c*_j on R' (lose: +), gain: c*_i d_j = -(d_j c*_i)
    if (a,b,s,g) not in OPS:
        (n1,n2),(m1,m2)=home[a],home[b]; k1,k2=ks(a,b,s,g); L=[]
        for i,j in BONDS:
            if g: L.append((c(i,s,*k1).T,c(j,s,m1,m2)))
            else: L.append((c(i,s,n1,n2),c(j,s,*k2).T))
        OPS[a,b,s,g]=L
    return OPS[a,b,s,g]
def G(a,b,s,g,x,y): return (1 if g else -1)*(-1)*sum(np.outer(A@x,B@y) for A,B in ops(a,b,s,g))
def supn(a,b,s,g,side,z):                 # sup over unit vectors t of |T part (t(x)z)| or |(z(x)t)|
    n=len(SEC[home[a]][1]) if side==0 else len(SEC[home[b]][1]); M=np.array([G(a,b,s,g,e,z).ravel() if side==0 else G(a,b,s,g,z,e).ravel() for e in np.eye(n)]); return M
class Pt:
    def __init__(p,U,h_):
        p.U,p.h=U,h_; p.v={};p.e={};p.w={};p.d={};p.r2={}
        for n in (4,2):
            k=home[n]; e,v=np.linalg.eigh(h(k,U)); x=v[:,0]; x=x*np.sign(x[np.argmax(abs(x)>.1)]); W=SEC[k][1]; w=x@(W*x); r=h_*np.linalg.norm((W-w)*x)+PAD; gap=e[1]-2*h_-e[0]-h_*w-PAD
            assert r/gap<.1; p.v[n]=x;p.e[n]=e[0];p.w[n]=w;p.d[n]=1.01*r/gap;p.r2[n]=r*r/gap
        p.mu=(p.e[4]-p.e[2])/2;p.e0=2*p.e[2]-p.e[4]; p.eg={}
    def eig(p,k):
        if k not in p.eg: e,V=np.linalg.eigh(h(k,p.U)); p.eg[k]=(e-p.mu*sum(k)-p.e0,V)
        return p.eg[k]
    def solve(p,k1,k2,F,cut): (l1,V1),(l2,V2)=p.eig(k1),p.eig(k2); D=l1[:,None]+l2[None]; C=V1.T@F@V2; return V1@np.where(D>cut,C/np.where(D>cut,D,1),0)@V2.T
    def KY(p,k1,k2,Y): m=lambda k:h(k,p.U)-(p.mu*sum(k)+p.e0)*np.eye(len(SEC[k][1])); return m(k1)@Y+Y@m(k2)
    def lam(p): E=[(l-0,k) for k in SEC for l in p.eig(k)[0]]; return E
DOP=sum((-1)**i*(c((i+1)%4,1,1,2)@c(i,0,2,2)+c(i,1,1,2)@c((i+1)%4,0,2,2)) for i in range(4))   # pair operator from (2,2) to (1,1)
WMIN=[9e9]
def box(U,h_):
    p=Pt(U,h_); w=abs(p.v[2]@DOP@p.v[4])-np.linalg.norm(DOP@p.v[4])*p.d[2]-np.linalg.norm(DOP.T@p.v[2])*p.d[4]-8*p.d[2]*p.d[4]-PAD; WMIN[0]=min(WMIN[0],w)
    # gap: every charge; in the box E_n(U)>=E_n(U0)-h*wmax(n) etc.
    wm=lambda n:min(n//2+0.,4.)
    g=9e9
    for k in SEC:
        l=p.eig(k)[0]; n=sum(k); l=l[1:] if k in home.values() else l
        # k(U)=h(U)-n mu-e0 ; change of n mu+e0 = d4(n/2-1)+d2(2-n/2), |d4|<=h w4+r2, |d2|<=h w2+r2
        if len(l): g=min(g,l[0]-h_*wm(n)-abs(n/2-1)*(h_*p.w[4]+p.r2[4])-abs(2-n/2)*(h_*p.w[2]+p.r2[2])-PAD)
    lev=p.eig((2,1))[0]; e0,e1=lev[0],lev[2]; assert abs(lev[1]-lev[0])<1e-8
    def quad(a,b,vecs,sgn,Ntot,upper):    # vecs: list of (a,b,x,y,coef); value of <G,K^{-1}G>: lower (upper=0) or upper bound over the box
        val=0.;Y2=0.;YW=0.;gy=0.;rho2=0.;pole=0.; tot=[]
        for s,gn in chan:
            Fs={}
            for (aa,bb,x,y,co) in vecs:
                kk=ks(aa,bb,s,gn); Fs[kk]=Fs.get(kk,0)+co*G(aa,bb,s,gn,x,y); 
            for (k1,k2),F in Fs.items(): tot.append((k1,k2,F))
        merged={}
        for k1,k2,F in tot: merged[k1,k2]=merged.get((k1,k2),0)+F
        out=[]
        for (k1,k2),F in merged.items():
            Y=p.solve(k1,k2,F,(e0+e1)*.7 if upper else 1e-6); KY=p.KY(k1,k2,Y); val+=2*np.sum(F*Y)-np.sum(Y*KY); w1,w2=SEC[k1][1],SEC[k2][1]; WY=w1[:,None]*Y+Y*w2[None]
            out.append((Y,F-KY,WY))
        nY=np.sqrt(sum(np.sum(Y*Y) for Y,_,_ in out)); yWy=sum(np.sum(Y*WY) for Y,_,WY in out); res=np.sqrt(sum(np.sum(r*r) for _,r,_ in out))
        n4=Ntot/2-2; shift=(n4*p.w[4]+(4-Ntot/2)*p.w[2]); r2=n4*p.r2[4]+(4-Ntot/2)*p.r2[2]                                           # N mu+2 e0 = n4*E4+(4-N/2)*E2
        dK=h_*abs(yWy-shift*nY**2)+r2*nY**2; dKY=h_*np.sqrt(sum(np.sum((WY-shift*Y)**2) for Y,_,WY in out))+r2*nY
        return val,nY,dK,dKY,res
    def dG(vecs):                         # sup of |G(U)-G(U0)|
        t=0.
        for side,n in ((0,None),(1,None)):
            pass
        tot=0.
        for idx,(aa,bb,x,y,co) in enumerate(vecs):
            for side,nn,z in ((0,aa,y),(1,bb,x)):
                M=np.concatenate([supn(aa,bb,s,gn,side,z) for s,gn in chan],axis=1); tot+=abs(co)*p.d[nn]*np.sqrt(np.linalg.eigvalsh(M@M.T)[-1])
            tot+=abs(co)*2*len(BONDS)*p.d[aa]*p.d[bb]
        return tot*(1+1e-9)+PAD
    v4,v2=p.v[4],p.v[2]; q=1/np.sqrt(2)
    v44=[(4,4,v4,v4,1.)];v22=[(2,2,v2,v2,1.)];va=[(4,2,v4,v2,q),(2,4,v2,v4,-q)]
    if h_==0:
        pt={}
        for nm,vs,N in (('e44',v44,8),('e22',v22,4),('e42',[(4,2,v4,v2,1.)],6)): pt[nm]=-quad(0,0,vs,1,N,0)[0]
        vs=[(4,2,v4,v2,q),(2,4,v2,v4,q)]; es=-quad(0,0,vs,1,6,0)[0]; ea=-quad(0,0,va,1,6,0)[0]; X=(es-ea)/2; pt['X']=X; pt['D']=(pt['e44']+pt['e22']-2*pt['e42'])/(2*abs(X)); pt['g']=g; return pt
    sh=h_*(3+2*p.w[4]+2*p.w[2])+2*p.r2[4]+2*p.r2[2]+PAD             # change of any level of k+k' used below (at most three double occupancies)
    low=lambda n,j=0:min(p.eig(k)[0][j] for k in SEC if sum(k)==n)
    def both(a,vecs,N,kap):
        A,nY,dK,dKY,res=quad(a,a,vecs,1,N,0); dg=dG(vecs); assert kap-sh>0; rho=res+dg+dKY; return A-2*dg*nY-dK,A+2*dg*nY+dK+rho*rho/(kap-sh)
    lo44,up44=both(4,v44,8,low(3)+low(5)); lo22,up22=both(2,v22,4,low(1)+low(3))
    A,nY,dK,dKY,res=quad(4,2,va,1,6,1); dg=dG(va); kap=e0+e1-h_*(2+p.w[4]+p.w[2])-p.r2[4]-p.r2[2]-PAD; assert kap>0; rho=res+dg+dKY
    d3=2*h_/(e1-e0-2*h_); up=A+2*dg*nY+dK+rho*rho/kap+2*(e0+h_)*4*d3*d3*nY*nY
    vs=[(4,2,v4,v2,q),(2,4,v2,v4,q)]; A,nY,dK,dKY,res=quad(4,2,vs,1,6,0); los=A-2*dG(vs)*nY-dK      # lower bound of -e_s; any trial vector gives a lower bound
    f=lo44+lo22-2*up; X2=los-up; V=los-up44-up22                      # 2|X| = A_s-A_a >= X2 ; V = A_s+A_a-A_44-A_22 >= V since A_a >= 0
    return (f-1e-7 if X2>0 and V>0 else -1),g
if __name__=='__main__':
    U1,U2,H=map(float,sys.argv[2:5])
    if H==0:
        for U in np.arange(U1,U2+1e-9,.25): r=box(U,0.); print('U=%.2f %s'%(U,con),' '.join('%s=%.7f'%t for t in r.items()),flush=True)
        print('RESULT B POINTS'); sys.exit()
    U=U1;n=0;mf=mg=9e9;h_=H
    while U<U2-1e-12:
        h_=min(h_*1.5,H)
        while 1:
            hh=min(h_,(U2-U)/2)
            try: f,g=box(U+hh,hh*(1+1e-9)); ok=f>0 and g>0
            except AssertionError: ok=False
            if ok: break
            h_/=2
            if h_<1e-7: print('NOT PROVED near U = %.7f'%U); sys.exit(1)
        U+=2*hh;n+=1;mf=min(mf,f);mg=min(mg,g)
    print('RESULT B %s: X<0, 0<D<1 and gap>0 for all U in [%g,%g], %d boxes, smallest bounds 2|X|-V %.3g gap %.3g, |<2|D_R|4>| >= %.4f'%(con,U1,U2,n,mf,mg,WMIN[0]))
