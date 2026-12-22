# Test in double precision (not part of the proof): electrons at small lambda. Uses plaquette_data.solve/coupl for the comparison numbers.
# Part A: 12 sites, all electrons, no truncation. Exact Feshbach map onto the pair states; W sparse in the 24-bit Fock basis, K inverted in the plaquette eigenbasis.
#   A1: one row R1-R2-R3 with 12,10,8,6 electrons: E(m)/lambda^4, middle weight, <Psi_2|D|Psi_1> = c.
#   A2: two scales in one cluster containing a triangle of contacts: contact R1->R2 lambda^2, R1->R3 lambda^3, R2->R3 al*lambda^3.
# Part B: two blocks = six plaquettes (24 sites), every plaquette cut to its lowest states (2,4 and lowest doublets with 3 and 5 electrons), all signs kept.
import numpy as np, itertools, sys, time
sys.path.insert(0,__import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from plaquette_data import solve,coupl,C,par,row,up,dn
from scipy.sparse import coo_matrix
from scipy.linalg import eigh
def lowest(A,PW,F0,solveQ,W,n,tau2):
    """exact lowest n energies and vectors: E in spec of -<W a|(K+W-E)^{-1}|W b>, E iterated"""
    out=[]
    E=0.
    for it in range(3):
        X=[solveQ(p,E) for p in PW];F=-np.array([[np.vdot(p,x) for x in X] for p in PW]);F=(F+F.T)/2;w,v=np.linalg.eigh(F);E=w[0]
    return w,v,X
def cg(op,prec,b,tol=1e-12):
    x=prec(b);r=b-op(x);z=prec(r);p=z.copy();rz=np.vdot(r,z);r0=np.sqrt(abs(np.vdot(b,prec(b))))
    for i in range(60):
        if np.sqrt(abs(rz))<tol*r0:break
        q=op(p);a=rz/np.vdot(p,q);x+=a*p;r-=a*q;z=prec(r);n=np.vdot(r,z);p=z+(n/rz)*p;rz=n
    return x
class Cl:
    def __init__(s,U,m):
        s.h,s.E,s.mu,s.k,s.Q,s.lab=solve(U);ne=6-m;half=[c for c in itertools.combinations(range(12),ne)]
        f=lambda c:sum(1<<(8*(j//4)+j%4) for j in c);u=np.array([f(c) for c in half],np.int64);s.S=np.sort((u[:,None]+16*u[None,:]).ravel());s.m=m
        z=sorted(np.argsort(s.k)[:2],key=lambda j:s.lab[j,0]);s.v={1:s.Q[:,z[0]],0:s.Q[:,z[1]]};s.conf=list(itertools.combinations(range(3),m))
        K=s.k;pass
        s.P=[]
        for c in s.conf:
            x=[s.v[int(i in c)] for i in range(3)];s.P.append(np.einsum('a,b,c->abc',x[2],x[1],x[0]).ravel()[s.S])
    def contact(s,a,b,t):                       # plaquette a site1-site0 of b, a site2-site3 of b, both spins
        R=[];C_=[];D=[];S=s.S
        for i,j in ((8*a+1,8*b),(8*a+2,8*b+3)):
            for o in (0,4):
                for p,q in ((i+o,j+o),(j+o,i+o)):
                    ok=np.nonzero((S>>q&1)&~(S>>p&1)&1)[0];x=S[ok];lo,hi=min(p,q),max(p,q);mk=((1<<hi)-1)^((1<<(lo+1))-1)
                    y=x&mk;par_=np.zeros(len(x),np.int64)
                    for bt in range(24):par_^=y>>bt&1
                    R.append(np.searchsorted(S,x^(1<<p)^(1<<q)));C_.append(ok);D.append(-t*(1-2.*par_))
        return coo_matrix((np.concatenate(D),(np.concatenate(R),np.concatenate(C_))),shape=(len(S),)*2).tocsr()
    def setup(s):                               # sparse block transforms on the sector: eigenvector j of a block sits in the slot of the j-th Fock state of that block
        Qt=np.zeros((256,256));kt=np.zeros(256);key=[(bin(x&15).count('1'),bin(x>>4).count('1')) for x in range(256)];lk=[(a,n-a) for n,a in s.lab]
        s.slot={}
        for q in set(key):
            f=[x for x in range(256) if key[x]==q];e=[j for j in range(256) if lk[j]==q];Qt[np.ix_(f,f)]=s.Q[np.ix_(f,e)];kt[f]=s.k[e]
        S=s.S;s.R=[];nz=[np.nonzero(abs(Qt[:,x])>1e-14)[0] for x in range(256)]
        for p in range(3):
            loc=(S>>(8*p))&255;I=[];J=[];D=[]
            for x in range(256):
                i=np.nonzero(loc==x)[0]
                if not len(i):continue
                y=nz[x];t=(S[i]-(x<<(8*p)))[:,None]+(y[None,:]<<(8*p));I.append(np.searchsorted(S,t.ravel()).astype(np.int32));J.append(np.repeat(i,len(y)).astype(np.int32));D.append(np.tile(Qt[y,x],len(i)))
            from scipy.sparse import csr_matrix
            s.R.append(csr_matrix((np.concatenate(D),(np.concatenate(I),np.concatenate(J))),shape=(len(S),)*2))
        s.Rt=[r.T.tocsr() for r in s.R];k3=sum(kt[(S>>(8*p))&255] for p in range(3));s.z=k3<1e-9;s.k3=k3
    def toF(s,y):
        for r in s.R:y=r@y
        return y
    def toE(s,y):
        for r in s.Rt:y=r@y
        return y
    def run(s,W):                               # solve (1+D(W-E)D)y=D W|a>, D=k^{-1/2} on Q, 0 on P; F=-<b|b'> form
        if not hasattr(s,'R'):s.setup()
        with np.errstate(divide='ignore'):D=np.where(s.z,0.,1/np.sqrt(np.where(s.z,1.,s.k3)))
        PW=[D*s.toE(W@p) for p in s.P];leak=max(abs(np.vdot(a,W@b)) for a in s.P for b in s.P);E=0.;Y=[p.copy() for p in PW]
        for it in range(2):
            op=lambda y:y+D*s.toE(W@s.toF(D*y))-E*D*D*y
            for c_,p in enumerate(PW):
                x=Y[c_];r=p-op(x);q=r.copy();rr=r@r;r0=p@p
                for _ in range(60):
                    if rr<1e-22*r0:break
                    Aq=op(q);al=rr/(q@Aq);x=x+al*q;r=r-al*Aq;n=r@r;q=r+(n/rr)*q;rr=n
                Y[c_]=x
            F=-np.array([[p@y for y in Y] for p in PW]);w,v=np.linalg.eigh((F+F.T)/2);E=w[0]
        c=v[:,0];psi=sum(a*(p-s.toF(D*y)) for a,p,y in zip(c,s.P,Y));nr=np.linalg.norm(psi);return w,c,psi/nr,nr,leak
def Dop(S1,S2):                                 # D=sum_R sum_edges sign (c_i^up c_j^dn + c_j^up c_i^dn) from list S1 to list S2, sparse
    R=[];C_=[];V=[]
    for r in range(3):
        for (i,j),sg in {(0,1):1,(2,3):1,(1,2):-1,(3,0):-1}.items():
            for a,b in ((i,j),(j,i)):
                p,q=8*r+a,8*r+4+b;ok=np.nonzero((S1>>p&1)&(S1>>q&1))[0];x=S1[ok]
                cnt=lambda y:np.array([0,1]*1)[0] if len(y)==0 else sum((y>>t&1) for t in range(24))
                s1=1-2.*(cnt(x&((1<<q)-1))%2);y=x^(1<<q);s2=1-2.*(cnt(y&((1<<p)-1))%2);R.append(np.searchsorted(S2,y^(1<<p)));C_.append(ok);V.append(sg*s1*s2)
    return coo_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C_))),shape=(len(S2),len(S1))).tocsr()
def partA(U):
    h,E,mu,k,Q,lab=solve(U);e44,e22,e24,_,X=coupl(k,Q,lab,[(1,0,1.),(2,3,1.)])[:5];u=e24-e44;V=e44+e22-2*e24;R=row(u,V,X)
    print(f"U={U}  A1 one row: E(m)/lam^4 exact 12-site against the formula");keep={}
    cl={m:Cl(U,m) for m in (1,2,3)}
    for lam2 in (1e-3,2.5e-4):
        for m in (3,2,1):
            s=cl[m];W=s.contact(0,1,lam2)+s.contact(1,2,lam2);w,c,psi,nr,leak=s.run(W);keep[m]=psi
            pr=2*e44+R[m][1][0];mid=sum(a*a for a,z in zip(c,s.conf) if 1 in z)
            print(f"   lam^2={lam2:.2e} electrons {12-2*m:2d} dim {len(s.S):6d}: E/lam^4={w[0]/lam2**2:+.4f} formula {pr:+.4f}  middle weight {mid:.4f} formula {sum(a*a for a,z in zip(R[m][2],R[m][0]) if 1 in z):.4f}  weight outside pairs {1-1/nr**2:.1e}",flush=True)
        D=Dop(cl[1].S,cl[2].S);print(f"   |<Psi_2|D|Psi_1>| = {abs(keep[2]@(D@keep[1])):.4f}")
    print("  A2 two scales with a triangle of contacts: [E - lam^4 E_in]/lam^6 against first order in the outer contacts")
    al=1.0024;ex=abs(X)
    for m,Ein,first in ((1,2*0+e44+u-ex,None),(2,e44+u-ex+0,None)):
        # inner pair block (R1,R2) with one or two pairs; levels: 0: e44, 1: e44+u-|X|, 2: e44+2u+V
        lev={0:e44,1:e44+u-ex,2:e44+2*u+V};best=min(lev[a] for a in range(max(0,m-1),min(2,m)+1));a=[a for a in lev if lev[a]==best and m-1<=a<=m][0]
        n3=m-a;n=a/2;pred=(1+al**2)*(e44+u*(n+n3)+V*n*n3)
        for lam in (.04,.02,.01):
            s=cl[m];W=s.contact(0,1,lam**2)+s.contact(0,2,lam**3)+s.contact(1,2,al*lam**3);w,c,psi,nr,leak=s.run(W)
            print(f"   lam={lam:.2f} pairs {m}: {(w[0]-lam**4*best)/lam**6:+.3f}  predicted {pred:+.3f}   difference/lam^2 = {((w[0]-lam**4*best)/lam**6-pred)/lam**2:+.1f}",flush=True)
def partB(U,wrong=False):
    h,E,mu,k,Q,lab=solve(U);keep=[]
    for n,ct in ((2,1),(4,1),(3,1),(5,1)):
        i=np.nonzero(lab[:,0]==n)[0];lv=k[i].min();keep+=[j for j in i if k[j]<lv+1e-8]
    keep=np.array(keep);d=len(keep);q=Q[:,keep];kk=k[keep];kk[:2]=0;nn=lab[keep,0];nu=lab[keep,1];pr=1-2.*(nn%2);c={(i,o):q.T@C[i+4*o]@q for i in range(4) for o in (0,1)}
    # couplings of the cut model by the same second-order formula
    def T(a,b,bonds):
        M=np.zeros((d,d));ea,eb=np.eye(d)[a],np.eye(d)[b]
        for i,j in bonds:
            for o in (0,1):M+=-(np.outer(c[i,o].T@(pr*ea),c[j,o]@eb)+np.outer(pr*(c[i,o]@ea),c[j,o].T@eb))
        return M
    con=[(1,0),(2,3)];K=kk[:,None]+kk[None,:];Rz=1/np.where(K<1e-9,np.inf,K);t={x:T(*x,con) for x in ((0,0),(1,1),(0,1),(1,0))};f=lambda a,b:-(t[a]*Rz*t[b]).sum()
    e22,e44,e24,X=f((0,0),(0,0)),f((1,1),(1,1)),f((0,1),(0,1)),f((0,1),(1,0));u=e24-e44;V=e44+e22-2*e24;r1=np.hypot(u,8**.5*X);r2=np.hypot(u+V,8**.5*X)
    dm=-.5*(-u/r1+(u+V)/r2);de=(1-dm)/2;al=(de/2/abs(dm))**.5;p2=.5*(1-u/r1);g=.5*(1+(u+V)/r2);mm,ee,f12,f13=p2**.5,((1-p2)/2)**.5,((1-g)/2)**.5,g**.5;re=mm*f12+ee*f13;rm=2*ee*f12
    print(f"U={U} part B: {d} states per plaquette (charges {sorted(nn)}); e44={e44:.4f} e22={e22:.4f} e24={e24:.4f} X={X:.4f} alpha*={al:.5f}")
    def levels(m,lam,a):                         # m pairs of holes on 6 plaquettes, Sz=0
        L=[(x,) for x in range(d)];tot=24-2*m
        S=np.array(np.meshgrid(*[np.arange(d)]*6,indexing='ij'),np.int8).reshape(6,-1);ok=(nn[S].sum(0)==tot)&(nu[S].sum(0)*2==tot);S=S[:,ok];w=d**np.arange(6)[::-1];code=(S*w[:,None]).sum(0);n=S.shape[1]
        R=[];Cc=[];D=[];pa=nn[S]%2
        for A,B,tt in ((0,1,lam**2),(1,2,lam**2),(3,4,lam**2),(4,5,lam**2),(0,3,lam**3),(1,3,a*lam**3),(0,4,a*lam**3)):
            if tt==0:continue
            st=1-2.*(pa[A+1:B].sum(0)%2);M=np.zeros((d,)*4)    # <x y|T|p q>, string over the plaquettes in between
            for i,j in con:
                for o in (0,1):M+=-tt*(np.einsum('xp,p,yq->xypq',c[i,o].T,pr,c[j,o])+np.einsum('x,xp,yq->xypq',pr,c[i,o],c[j,o].T))
            for x,y,p,q_ in zip(*np.nonzero(abs(M)>1e-13)):
                ii=np.nonzero((S[A]==p)&(S[B]==q_))[0]
                if len(ii):R.append(np.searchsorted(code,code[ii]+(int(x)-int(p))*w[A]+(int(y)-int(q_))*w[B]));Cc.append(ii);D.append(M[x,y,p,q_]*st[ii])
        W=coo_matrix((np.concatenate(D),(np.concatenate(R),np.concatenate(Cc))),shape=(n,n)).tocsr();Kd=kk[S].sum(0);P=np.nonzero(Kd<1e-9)[0];Qi=np.nonzero(Kd>=1e-9)[0];WQQ=W[Qi][:,Qi];WQP=W[Qi][:,P].toarray();kq=Kd[Qi];E_=0.
        for it in range(3):
            Xs=np.column_stack([cg(lambda z:kq*z+WQQ@z-E_*z,lambda z:z/kq,WQP[:,j]) for j in range(len(P))]);F=W[P][:,P].toarray()-WQP.T@Xs;w_=np.linalg.eigvalsh((F+F.T)/2);E_=w_[:2].mean()
        return w_,n
    Jp=abs(X)*(re**2+2*al**2*re*rm)
    for name,a in (("alpha*",al),("alpha=0",0.),("0.8 alpha*",.8*al),("1.2 alpha*",1.2*al)):
        for lam in (.04,.02,.01):
            e=[levels(m,lam,a) for m in (2,3,4)];g=lam**6;Vp=(e[0][0][0]+e[2][0][0]-e[1][0][0]-e[1][0][1])/g;J=(e[1][0][1]-e[1][0][0])/2/g
            print(f"   {name:10s} lam={lam:.2f} (dims {[x[1] for x in e]}): V'={Vp:+9.4f} predicted {V*(de*de+2*a*a*de*dm):+9.4f} | J'={J:8.4f} predicted {abs(X)*(re**2+2*a*a*re*rm):8.4f}",flush=True)
if __name__=="__main__":
    t0=time.time()
    if 'B' in sys.argv[1]:partB(2.);print("seconds",round(time.time()-t0))
    if 'A' in sys.argv[1]:partA(2.);print("seconds",round(time.time()-t0))
