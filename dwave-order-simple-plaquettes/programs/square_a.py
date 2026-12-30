"""PROGRAM A for one and two squares: ball arithmetic (Arb), orbital basis, exact rational matrices.
usage: square_a.py table | cover LINK U1 U2 | p1 U1 U2 | links | root        LINK = parallel or plane; U1, U2 fractions
One plaquette in the orbitals 0,p,u,v of the ring: energies -2,2,0,0; repulsion U*W, W rational. The parities of N_u and N_v are conserved.
For a contact with hopping matrix M_ab in these orbitals (a on R, b on R'):
 |e44|=2 sum M_ab^2 [F(4-a,4+b)+F(4+a,4-b)], |e22| the same with 2, |e24|=2 sum M_ab^2[F(4-a,2+b)+F(4+a,2-b)], |X|=2|sum_{a,b in uv}M_ab M_a'b'| P,
 F(x,y)=<x(x)y,(k+k')^{-1}x(x)y>, P=sum x_m y_m x_n y_n/(e_m+e_n), x=c_u|4>, y=c*_v|2>.   f:=2|X|-V=|e44|+|e22|-2(|e24|-|X|); no pole at 2 eps_0 is left in f."""
import sys, numpy as np
from fractions import Fraction as Fr
from flint import arb, arb_mat, ctx
ctx.prec=100
Z=0;PI=1;UU=2;VV=3; up,dn=0,1
def m(a,s): return 2*a+s
phi=np.array([[1,1,1,1],[1,-1,1,-1],[1,0,-1,0],[0,1,0,-1]],float)/np.array([2,2,2**.5,2**.5])[:,None]
ST=range(256); cnt=lambda s:bin(s).count('1')
def ann(p,s): return (s^(1<<p),(-1)**cnt(s&((1<<p)-1))) if s>>p&1 else None
def cre(p,s): return (s^(1<<p),(-1)**cnt(s&((1<<p)-1))) if not s>>p&1 else None
key=lambda s:(cnt(s&0x55),cnt(s&0xAA),cnt(s>>4&3)%2,cnt(s>>6&3)%2)
SEC={}
for s in ST: SEC.setdefault(key(s),[]).append(s)
IDX={k:{s:i for i,s in enumerate(v)} for k,v in SEC.items()}
V4={(a,b,c,d):Fr(round(4*float(np.sum(phi[a]*phi[b]*phi[c]*phi[d]))),4) for a in range(4) for b in range(4) for c in range(4) for d in range(4)}
KIN=[-2,2,0,0]; MAT={}
def mats(k):
    if k not in MAT:
        L=SEC[k];n=len(L);T=np.zeros(n);W=[[Fr(0)]*n for _ in range(n)]
        for j,s in enumerate(L):
            T[j]=sum(KIN[p//2] for p in range(8) if s>>p&1)
            for (a,b,c,d),v in V4.items():
                if v==0: continue
                r=ann(m(d,dn),s)
                if not r: continue
                q=cre(m(c,dn),r[0]); 
                if not q: continue
                w=ann(m(b,up),q[0])
                if not w: continue
                z=cre(m(a,up),w[0])
                if z: W[IDX[k][z[0]]][j]+=v*r[1]*q[1]*w[1]*z[1]
        MAT[k]=(T,W,np.array([[float(x) for x in r] for r in W]))
    return MAT[k]
def B(x): return arb(x.numerator)/x.denominator if isinstance(x,Fr) else arb(float(x))
WB={}
def H(k,u,shift=0):
    T,W,_=mats(k);n=len(T)
    if k not in WB: WB[k]=arb_mat(n,n,[B(x) for r in W for x in r])
    M=WB[k]*u
    return M+arb_mat(n,n,[(B(T[i])-shift if i==j else arb(0)) for i in range(n) for j in range(n)])
def fl(k,U): T,_,W=mats(k); return np.diag(T)+U*W
def neg(k,u,s):                      # number of eigenvalues of h below s, certified
    A=H(k,u,s);n=A.nrows();a=[[A[i,j] for j in range(n)] for i in range(n)];c=0
    for p in range(n):
        d=a[p][p]
        if d<0:c+=1
        elif not d>0: raise ArithmeticError('pivot')
        for i in range(p+1,n):
            q=a[i][p]/d
            for j in range(p+1,n):a[i][j]-=q*a[p][j]
    return c
def low(k,U,j):                      # certified lower bound for the j-th eigenvalue (j=0,1..) at the rational point U; it does not decrease with U
    e=np.linalg.eigvalsh(fl(k,float(U)))
    if j>=len(e): return arb(10**6)
    s=arb(float(e[j]-1e-9*(1+abs(e[j]))))
    if neg(k,B(U),s)>j: raise ArithmeticError('low')
    return s
nrm=lambda M:sum((M[i,j]*M[i,j] for i in range(M.nrows()) for j in range(M.ncols())),arb(0)).abs_upper().sqrt().abs_upper()
def dot(P,Q): return sum((P[i,j]*Q[i,j] for i in range(P.nrows()) for j in range(P.ncols())),arb(0))
AM=lambda y:arb_mat(y.shape[0],y.shape[1],[arb(float(t)) for t in y.flatten()])
K4=(2,2,1,1);K2=(1,1,0,0)
class Box:
    def __init__(s,U0,h):
        s.U0,s.h=U0,h; s.u=arb(0,1)*B(h)+B(U0) if h else B(U0); s.lo=U0-h
        s.v4,s.E4,s.g4=s.ground(K4); s.v2,s.E2,s.g2=s.ground(K2)
        s.mu=(s.E4-s.E2)/2; s.e0=2*s.E2-s.E4; s.memo={}
    def ground(s,k):
        e,v=np.linalg.eigh(fl(k,float(s.U0))); x=AM(v[:,:1]); x=x*(1/dot(x,x).sqrt()); h=H(k,s.u); hx=h*x; e0=dot(x,hx); r=nrm(hx-x*e0)
        gap=low(k,s.lo,1)-e0; q=(r/gap).abs_upper()
        if not q<arb(1)/10: raise ArithmeticError('box too wide')
        err=(q*arb('1.01')).abs_upper(); E=e0-(r*r/gap).abs_upper()*(arb(1)/2+arb(0,1)/2)
        i=int(np.argmax(abs(v[:,0]))); sg=1 if v[i,0]>0 else -1
        return arb_mat(len(e),1,[sg*x[i,0]+arb(0,1)*err for i in range(len(e))]),E,gap
    def act(s,k,x,a,sp,cr):              # c or c* on orbital a, spin sp
        dst=None;out={}
        for i,t in enumerate(SEC[k]):
            r=(cre if cr else ann)(m(a,sp),t)
            if r: dst=key(r[0]); out[r[0]]=x[i,0]*r[1]
        return dst,arb_mat(len(SEC[dst]),1,[out.get(t,arb(0)) for t in SEC[dst]])
    def eps(s,k,j=0):                    # lower bound of the j-th eigenvalue of k_R in the sector, over the box
        if (k,j) not in s.memo: s.memo[k,j]=low(k,s.lo,j)-s.mu*(k[0]+k[1])-s.e0
        return s.memo[k,j]
    def kb(s,k): return H(k,s.u,s.mu*(k[0]+k[1])+s.e0)
    def form(s,k1,k2,G,kap,anti=0):             # <G,(k+k')^{-1}G>, kap lower bound of k+k' on a space that contains G and is invariant
        if not kap>0: raise ArithmeticError('kappa')
        n=lambda k:np.linalg.eigh(fl(k,float(s.U0))-(float(s.e0.mid())+float(s.mu.mid())*(k[0]+k[1]))*np.eye(len(SEC[k])))
        (l1,V1),(l2,V2)=n(k1),n(k2); g=np.array([[float(G[i,j].mid()) for j in range(G.ncols())] for i in range(G.nrows())])
        if k1==k2 and anti: g=(g-g.T)/2
        co=V1.T@g@V2; den=l1[:,None]+l2[None,:]; co=np.where(den>float(kap.mid())*.5,co/np.maximum(den,1e-3 if s.h else 1e-9),0); Y=V1@co@V2.T; Y=AM((Y-Y.T)/2 if k1==k2 and anti else Y)   # exactly antisymmetric: orthogonal to the pole for every U
        KY=s.kb(k1)*Y+Y*s.kb(k2); r=nrm(G-KY)
        return 2*dot(G,Y)-dot(Y,KY)+(r*r/kap).abs_upper()*(arb(1)/2+arb(0,1)/2)
    def F(s,A,Bb,kap=None):
        (k1,x),(k2,y)=A,Bb; return s.form(k1,k2,x*y.transpose(),s.eps(k1)+s.eps(k2) if kap is None else kap)
    def run(s,contacts,full):
        ch={}
        for nm,k,v in (('4',K4,s.v4),('2',K2,s.v2)):
            for a in range(4):
                for cr in (0,1): ch[nm+'-+'[cr]+str(a)]=s.act(k,v,a,up if not cr else up,cr)
        memo={}
        def FF(p,q):
            a,b=int(p[2]),int(q[2]); sw=lambda c:{'0':'0','1':'1','2':'3','3':'2'}[c]
            best=[(p,q),(p[:2]+sw(p[2]),q),(p,q[:2]+sw(q[2])),(p[:2]+sw(p[2]),q[:2]+sw(q[2]))]   # quarter turn on either plaquette: u<->v
            key_=min(best)
            if key_ not in memo: memo[key_]=s.F(ch[key_[0]],ch[key_[1]])
            return memo[key_]
        x=s.act(K4,s.v4,UU,up,0); y=s.act(K2,s.v2,VV,dn,1); assert x[0]==y[0]; k3=x[0]
        XY=x[1]*y[1].transpose(); anti=(XY-XY.transpose()); kap=s.eps(k3,0)+s.eps(k3,1); Dl=s.form(k3,k3,anti,kap,1)/2      # F(x,y)-P
        P=None
        if full: sy=(XY+XY.transpose()); P=(s.form(k3,k3,sy,2*s.eps(k3,0))-s.form(k3,k3,anti,kap,1))/4                       # sum x_m y_m x_n y_n/(..) = (S-A)/4
        w=dot(x[1],y[1]); s.w=w; res={}
        for nm,M in contacts.items():
            e44=e22=rest=arb(0); q=sum(M[a][b]*M[5-a][5-b] for a in (2,3) for b in (2,3)); uv2=sum(M[a][b]**2 for a in (2,3) for b in (2,3)); assert q==uv2      # coherent: residues equal
            for a in range(4):
                for b in range(4):
                    t=B(M[a][b]**2)
                    if M[a][b]==0: continue
                    A,Bq=str(a),str(b)
                    e44+=2*t*(FF('4-'+A,'4+'+Bq)+FF('4+'+A,'4-'+Bq)); e22+=2*t*(FF('2-'+A,'2+'+Bq)+FF('2+'+A,'2-'+Bq))
                    rest+=2*t*FF('4+'+A,'2-'+Bq)+(2*t*FF('4-'+A,'2+'+Bq) if not (a>1 and b>1) else 0)
            diff=rest+2*B(uv2)*Dl; f=e44+e22-2*diff; r={'f':f,'e44':e44,'e22':e22}
            if full: X=2*B(q)*P; r.update(X=X,e24=X+diff,D=1-f/(2*X))
            res[nm]=r
        return res,w
h2=Fr(1,2)
def Mof(bonds):   # hopping matrix in orbital basis; entries for u,v carry sqrt2: M_ab = sum a_i b_j ; all products used are rational; M is returned exactly
    M=[[0]*4 for _ in range(4)]; c=[[1,1,1,1],[1,-1,1,-1],[1,0,-1,0],[0,1,0,-1]]
    for a in range(4):
        for b in range(4): M[a][b]=sum(c[a][i]*c[b][j] for i,j in bonds)
    return M
class Sq(object): pass
def norm2(a): return Fr(1,4) if a<2 else Fr(1,2)
class Q:         # number q*sqrt(r), r in {1,2}: only squares and products M_ab M_a'b' are needed
    def __init__(s,n,a,b): s.n,s.w=n,(a,b)
    def __eq__(s,o): return s.n==0 if o==0 else NotImplemented
    def __pow__(s,k): return Fr(s.n**2)*norm2(s.w[0])*norm2(s.w[1])
    def __mul__(s,o): return Fr(s.n*o.n)*norm2(s.w[0])*norm2(s.w[1])   # both in the uv block
def contact(b): M=Mof(b); return [[Q(M[i][j],i,j) for j in range(4)] for i in range(4)]
CON={'parallel':contact([(i,i) for i in range(4)]),'plane':contact([(1,0),(2,3)])}
def P1(U1,U2):                      # (P1) on [U1,U2]: E(n) concave in U -> chords below; variational lines above. returns min of k_R off the two ground states
    lo={};E=lambda U,k,j:low(k,U,j)
    def mn(U,nu,nd): return min((low(k,U,0) for k in SEC if k[0]==nu and k[1]==nd),key=lambda a:float(a.mid()))
    a,b=B(U1),B(U2); c={}
    for n,(nu,nd) in {3:(2,1),4:(2,2),2:(1,1)}.items(): c[n]=(mn(U1,nu,nd),mn(U2,nu,nd))
    var={}
    for n,k in ((4,K4),(2,K2)):      # best line above: variational energy of the vector at the middle
        e,v=np.linalg.eigh(fl(k,float(U1+U2)/2)); x=AM(v[:,:1]); nn=dot(x,x); var[n]=tuple((dot(x,H(k,t)*x)/nn) for t in (a,b))
    out=[]
    for i,t in enumerate((a,b)):     # linear functions of U: end points are enough
        l3,l4,l2=c[3][i],c[4][i],c[2][i]; v4,v2=var[4][i],var[2][i]
        out+= [l3-v4/2-v2/2, l4-2*v2, -2+l4/2-v2*3/2, l3+t-v4*3/2+l2/2, l2+2*t-2*v4+l2, -2+3*t-v4*5/2+l2*3/2, 4*t-3*v4+2*l2]      # n = 3,0,1,5,6,7,8
    # second levels for n = 4, 2: not decreasing in U
    top={4:var[4],2:var[2]}
    for n,(nu,nd),kk in ((4,(2,2),K4),(2,(1,1),K2)):
        sec=[low(k,U1,1 if k==kk else 0) for k in SEC if k[0]==nu and k[1]==nd]; mx=max(top[n],key=lambda a:float(a.mid())); out+=[s_-mx for s_ in sec]
    return min(out,key=lambda a:float(a.lower())).lower()
def table():
    for U in [Fr(k,4) for k in range(2,19)]+[Fr(1,10),Fr(12,5),Fr(13,5),Fr(229,50)]:
        b=Box(U,0); r,w=b.run(CON,1); k3=(1,2,0,1)
        e,v=np.linalg.eigh(fl(k3,float(U))-(float(b.e0.mid())+3*float(b.mu.mid()))*np.eye(len(SEC[k3]))); x=b.act(K4,b.v4,UU,up,0)[1]; y=b.act(K2,b.v2,VV,dn,1)[1]
        c=[sum(float(z[i,0].mid())*v[i,0] for i in range(len(v))) for z in (x,y)]; pole=(c[0]*c[1])**2/(2*e[0]); g=b.eps(k3,0)
        for nm in CON:
            q=r[nm]; X2=2*q['X']; assert q['X']>0
            print('CERT U=%-6s %-8s 2g=%s -e44=%s -e22=%s -e24=%s -X=%s D=%s in [%s, %s] ; 1-D = %.5f - %.5f [(|e44|+|e22|)/2|X| - (|e24|-|X|)/|X|]; |<2|D_R|4>|=%s ; share of the lowest 3+3 level in X (floating point) %.6f'%(U,nm,S(2*g),S(q['e44']),S(q['e22']),S(q['e24']),S(q['X']),S(q['D']),q['D'].lower().str(8,radius=False),q['D'].upper().str(8,radius=False),float(((q['e44']+q['e22'])/X2).mid()),float((2*(q['e24']-q['X'])/X2).mid()),S(4*abs(w)),pole*4/float((q['X']*(1 if nm=='parallel' else 4)).mid())),flush=True)
    print('RESULT TABLE OK')
def p1(lo,hi):
    U=lo; n=0; g=None; st=Fr(1,16)
    while U<hi:
        st=min(2*st,Fr(1,16),hi-U)
        while True:
            x=P1(U,U+st)
            if x>0: break
            st/=2
            if st<Fr(1,10**6): raise SystemExit('NOT PROVED (P1) at %s'%float(U))
        g=x if g is None or x<g else g; n+=1; U+=st
    print('CERT for all U in [%s, %s]: the lowest levels with 4 and with 2 electrons are simple (N_u, N_v odd for 4, even for 2) and every other level of k_R, of any charge, is above %s ; %d intervals'%(lo,hi,g.str(4,radius=False),n)); print('RESULT P1 OK')
def cover(nm,lo,hi):
    U=lo;n=0;fm=wm=None;h=Fr(1,64)
    while U<hi:
        h=min(h*2,Fr(1,64),(hi-U)/2)
        while True:
            try: r,w=Box(U+h,h).run({nm:CON[nm]},1); q=r[nm]; ok=bool(q['f']>0) and bool(q['X']>0) and bool(2*q['X']-q['f']>0) and bool(abs(w)>0)
            except ArithmeticError: ok=False
            if ok: break
            h/=2
            if h<Fr(1,10**7): raise SystemExit('NOT PROVED near U = %.7f'%float(U))
        f=(q['f']/(2*q['X'])).lower(); wl=4*abs(w).lower(); fm=f if fm is None or f<fm else fm; wm=wl if wm is None or wl<wm else wm; U+=2*h; n+=1
    print('CERT link %s, all U in [%s, %s]: X<0, 0<D<1, <2|D_R|4> != 0 ; %d boxes, 1-D > %s, |<2|D_R|4>| > %s'%(nm,lo,hi,n,fm.str(3,radius=False),wm.str(4,radius=False))); print('RESULT COVER OK')
def root():
    for k in range(2,9):
        U=Fr(k,4); b=Box(U,0); ch={}
        for nm,kk,vv in (('4',K4,b.v4),('2',K2,b.v2)):
            for a in (0,2):
                for cr in (0,1): ch[nm+'-+'[cr]+str(a)]=b.act(kk,vv,a,up,cr)
        FF=lambda p,q:b.F(ch[p],ch[q]); V={}
        for a in '02': V[a]=-4*(FF('4-'+a,'4+'+a)+FF('2-'+a,'2+'+a)-FF('4-'+a,'2+'+a)-FF('4+'+a,'2-'+a))
        r=(-V['0']/V['2']).sqrt(); assert V['0']<0 and V['2']>0; print('CERT U=%-4s V_00=%s V_uu=%s r_*=%s'%(U,S(V['0']),S(V['2']),r.str(10)),flush=True)
    print('RESULT ROOT OK')
def links():
    # every link made of bonds of one strength (any nonempty set of the 16 bonds): V=sum M_ab^2 V_ab, |X|<=2PS, S=sum over the uv block>=1/2, M_00^2<=16
    for U in [Fr(k,4) for k in range(2,19)]:
        E=[[[1 if (i,j)==(a,b) else 0 for j in range(4)] for i in range(4)] for a in range(4) for b in range(4)]; b=Box(U,0); v={}
        ch={}
        for nm,k,vv in (('4',K4,b.v4),('2',K2,b.v2)):
            for a in range(4):
                for cr in (0,1): ch[nm+'-+'[cr]+str(a)]=b.act(k,vv,a,up,cr)
        FF=lambda p,q:b.F(ch[p],ch[q])
        for a in range(4):
            for c in range(a,4):
                s=arb(0)
                for A,C in ((a,c),(c,a)):
                    A,C=str(A),str(C); s+=-(FF('4-'+A,'4+'+C)+FF('4+'+A,'4-'+C)+FF('2-'+A,'2+'+C)+FF('2+'+A,'2-'+C))+2*(FF('4-'+A,'2+'+C)+FF('4+'+A,'2-'+C))
                v[a,c]=s        # = (V_ac+V_ca)/2 for a!=c (each V has the factor 2 for the spins), V_aa for a=c
        r,w=b.run({'parallel':CON['parallel']},1); P=r['parallel']['X']/4; pos=all(bool(v[k]>0) for k in v if k!=(0,0)); assert pos
        uv=min((v[2,2],v[3,3],v[2,3]),key=lambda t:float(t.mid())); assert bool(abs(v[2,2]-v[2,3])<arb('1e-9')) and bool(abs(v[2,2]-v[3,3])<arb('1e-9'))
        neg0=arb(0) if v[0,0]>0 else -v[0,0]; print('CERT U=%-4s V_00=%s, all other V_ab > 0, smallest of them %s ; every one-strength link with X != 0 has D >= %s'%(U,S(v[0,0]),S(min((v[k] for k in v if k!=(0,0)),key=lambda t:float(t.mid()))),((uv-32*neg0)/(4*P)).lower().str(7,radius=False)),flush=True)
    print('RESULT LINKS OK')
S=lambda x:x.str(9,radius=False)
if __name__=='__main__':
    mode=sys.argv[1]
    if mode=='cover': cover(sys.argv[2],Fr(sys.argv[3]),Fr(sys.argv[4]))
    elif mode=='p1': p1(Fr(sys.argv[2]),Fr(sys.argv[3]))
    else: {'table':table,'links':links,'root':root}[mode]()
