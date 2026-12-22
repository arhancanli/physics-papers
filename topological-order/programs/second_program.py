"""Second program for the magnet, written from the text of the paper only; shares no code with the others.
Sites have a diagonal K (after rotation to its eigenbasis); V is a list of (coef,{site:matrix}).
Bloch recursion H Om = Om Heff with P Om = 1 gives effective Hamiltonians order by order; fixed point iteration
gives them at finite coupling.  usage: second_program.py links c wiring toric gadgets cross cell chain fib"""
import sys, itertools, numpy as np
from fractions import Fraction as Fr
np.set_printoptions(linewidth=150,precision=6,suppress=True)
I2=np.eye(2);X=np.array([[0,1.],[1,0]]);Z=np.diag([1.,-1]);iY=np.array([[0,1.],[-1,0]])   # iY = i sigma^y real
def kron(*a):
    r=np.eye(1)
    for m in a:r=np.kron(r,m)
    return r
def on(n,d):  return kron(*[d.get(i,I2) for i in range(n)])
class Sys:
    def __init__(s,K):          # K: list of on-site matrices, K>=0 with kernel ran P_z
        s.dim=[k.shape[0] for k in K]; s.U=[];s.e=[];s.r=[]
        for k in K:
            w,u=np.linalg.eigh(k); w[abs(w)<1e-12]=0; s.U.append(u);s.e.append(w);s.r.append(int((w==0).sum()))
        E=np.zeros(s.dim)
        for i,w in enumerate(s.e):E=E+w.reshape([-1 if j==i else 1 for j in range(len(K))])
        s.E=E.ravel(); s.idx=np.flatnonzero(s.E==0); s.q=len(s.idx)
        s.Ri=np.where(s.E>0,1/np.where(s.E>0,s.E,1),0)[:,None]
        s.Om0=np.zeros((len(s.E),s.q)); s.Om0[s.idx,np.arange(s.q)]=1
    def setbasis(s,i,u): s.U[i][:,:s.r[i]]=u     # fix a basis of ran P_i (columns)
    def rot(s,terms): return [(c,{i:s.U[i].T@m@s.U[i] for i,m in d.items()}) for c,d in terms]
    def app(s,terms,A):
        q=A.shape[1];out=np.zeros_like(A);sh=s.dim+[q];n=len(s.dim)
        for c,d in terms:
            B=A.reshape(sh)
            for i,m in d.items():
                pre=int(np.prod(s.dim[:i]));post=int(np.prod(s.dim[i+1:]))*q
                B=np.matmul(m,B.reshape(pre,s.dim[i],post))
            out+=c*B.reshape(-1,q)
        return out
    def bloch(s,V,nmax):        # V: dict order->terms (rotated)
        Om=[s.Om0];H=[None]
        for n in range(1,nmax+1):
            W=sum((s.app(V[j],Om[n-j]) for j in V if j<=n),np.zeros_like(s.Om0))
            H.append(W[s.idx].copy())
            for j in range(1,n):W-=Om[n-j]@H[j]
            Om.append(-s.Ri*W)
        return H
    def exact(s,V,lam,it=400,tol=1e-15):
        terms=[(c*lam**j,d) for j in V for c,d in V[j]];Om=s.Om0.copy();h0=None
        for k in range(it):
            W=s.app(terms,Om);h=W[s.idx];On=s.Om0-s.Ri*(W-Om@h)
            dl=abs(On-Om).max();Om=On
            if dl<tol:break
        return s.app(terms,Om)[s.idx]
def scal(h): return abs(h-np.eye(len(h))*np.trace(h)/len(h)).max()
# ---------- spins
def S(i,n=4):  return [on(n,{i:X/2}),on(n,{i:iY/2}),on(n,{i:Z/2})]    # second one is i S^y; S^yS^y=-(iSy)(iSy)
SG=[1,-1,1]
def dot(i,j): return sum(g*a@b for g,a,b in zip(SG,S(i),S(j)))
Kt=1.5*np.eye(16)+sum(dot(i,j) for i in range(4) for j in range(i))
w,u=np.linalg.eigh(Kt);sing=u[:,:2]
a=sing.T@dot(0,1)@sing;e,v=np.linalg.eigh(a);sing=sing@v[:,::-1]        # Z=+1 <-> S1.S2=+1/4
if (sing.T@dot(0,2)@sing)[0,1]<0:sing[:,1]*=-1
def link(t,u,J,c=1.):
    J=np.array(J,float);U_,s_,Vt=np.linalg.svd(J);out=[]
    for r in range(4):
        if s_[r]>1e-13:
            for g,al in zip(SG,range(3)):
                out.append((c*g*s_[r],{t:sum(U_[i,r]*S(i)[al] for i in range(4)),u:sum(Vt[r,i]*S(i)[al] for i in range(4))}))
    return out
JZ=np.zeros((4,4));JZ[0,0]=JZ[1,1]=2*3**.5
JX=np.zeros((4,4));JX[0,0]=4;JX[0,1]=JX[1,0]=2;JX[0,2]=JX[2,0]=4
def spinsys(nt):
    s=Sys([Kt]*nt)
    for i in range(nt):s.setbasis(i,sing)
    return s
def links():
    up=[np.array([0,1.]),np.array([3**.5/2,-.5]),np.array([-3**.5/2,-.5])]
    r=0
    for p,(i,j,k,l) in enumerate([(0,1,2,3),(0,2,1,3),(0,3,1,2)]):
        t=-.25*I2+.5*(up[p][0]*X+up[p][1]*Z)
        r=max(r,abs(sing.T@dot(i,j)@sing-t).max(),abs(sing.T@dot(k,l)@sing-t).max())
    print("Lemma tet(c): max error",r, " K_t levels",np.round(np.linalg.eigvalsh(Kt),12)[[0,1,2,10,11,15]])
    s=spinsys(2)
    def h(J):return s.bloch({1:s.rot(link(0,1,J))},2)
    ZZ,XX=np.kron(Z,Z),np.kron(X,X);f=.5*(np.kron(Z,I2)+np.kron(I2,Z))
    H=h(JZ);print("Z-link: |H1|",abs(H[1]).max()," |h_Z-(-ZZ'+(Z+Z')/2-5/2)|",abs(H[2]-(-ZZ+f-2.5*np.eye(4))).max())
    H=h(JX);print("X-link: |H1|",abs(H[1]).max()," |h_X-(-XX'+(Z+Z')/2-2)|",abs(H[2]-(-XX+f-2*np.eye(4))).max())
    JW=np.zeros((4,4));JW[0,0]=4;JW[0,1]=JW[1,0]=2;JW[0,2]=JW[3,0]=4   # wrong: spin 4 instead of 3 on t
    H=h(JW);print("WRONG X-link (one bond moved 3->4): error",abs(H[2]-(-XX+f-2*np.eye(4))).max(),"must be >0.1")
    rng=np.random.default_rng(5);E=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]])/2.;m=0
    for _ in range(20):
        M=rng.normal(size=(2,2));Q=np.array([[a@M@b for b in up] for a in up]);C=8/3*Q.max()+rng.random()
        J=E[1:].T@np.sqrt(C-8/3*Q)@E[1:];J+=max(0,-J.min());assert J.min()>=-1e-14
        T=sum(M[a,b]*np.kron([X,Z][a],[X,Z][b]) for a in range(2) for b in range(2))
        m=max(m,abs(h(J)[2]-(-1.5*C*np.eye(4)+T)).max())
    print("Lemma bal, 20 random M, all J>=0: max error",m)
# ---------- c exactly
class Q2:
    __slots__=("a","b")
    def __init__(s,a,b=0):s.a=Fr(a);s.b=Fr(b)
    def __add__(s,o):return Q2(s.a+o.a,s.b+o.b)
    def __sub__(s,o):return Q2(s.a-o.a,s.b-o.b)
    def __mul__(s,o):return Q2(s.a*o.a+2*s.b*o.b,s.a*o.b+s.b*o.a)
    def inv(s):n=s.a*s.a-2*s.b*s.b;return Q2(s.a/n,-s.b/n)
    def nz(s):return s.a!=0 or s.b!=0
def solve(A,B):
    n=len(A);A=[r[:]+q[:] for r,q in zip(A,B)]
    for i in range(n):
        p=next(r for r in range(i,n) if A[r][i].nz());A[i],A[p]=A[p],A[i];v=A[i][i].inv();A[i]=[v*x for x in A[i]]
        for r in range(n):
            if r!=i and A[r][i].nz():f=A[r][i];A[r]=[x-f*y for x,y in zip(A[r],A[i])]
    return [r[n:] for r in A]
def cexact(bad=False):
    def K(met):          # sum of k over corners; k=2r2-2Xg if met once, else 2r2-2Xg-2Zg
        M=[[Q2(0) for _ in range(16)] for _ in range(16)]
        for x in range(16):
            M[x][x]=Q2(0,8)
            for c in range(4):
                M[x][x^(1<<c)]=Q2(-2)
                if c not in met:M[x][x]=M[x][x]-Q2(2*(1-2*(x>>c&1)))
        return M
    h=Fr(1,2);p1=[[Q2(h,h*h),Q2(0,h*h)],[Q2(0,h*h),Q2(h,-h*h)]]          # (1+(X+Z)/r2)/2
    PG=[[Q2(1) for _ in range(16)] for _ in range(16)]
    for x in range(16):
        for y in range(16):
            for c in range(4):PG[x][y]=PG[x][y]*p1[x>>c&1][y>>c&1]
    tot=Q2(0);vals={}
    for pi in itertools.permutations(range(4)):       # link i joins corners i,i+1
        cnt=[0]*4;B=PG
        for l in pi[:3]:
            cnt[l]+=1;cnt[(l+1)%4]+=1
            met={c for c in range(4) if cnt[c]%2==1} if not bad else {c for c in range(4) if cnt[c]>0}
            B=solve(K(met),B)
        tr=Q2(0)
        for x in range(16):tr=tr+B[x][x]
        tot=tot+tr;vals[(tr.a,tr.b)]=vals.get((tr.a,tr.b),0)+1
    return tot,vals
def cpart():
    t,v=cexact();print("c = %s + %s sqrt2 ="%(t.a,t.b),float(t.a)+float(t.b)*2**.5);[print("  value %s+%s r2  x%d"%(k[0],k[1],n)) for k,n in v.items()]
    print("equals 3881 sqrt2/2048:",t.a==0 and t.b==Fr(3881,2048))
    t,v=cexact(True);print("WRONG variant (twice-met corner treated as met):",float(t.a)+float(t.b)*2**.5,"must differ")
# ---------- wiring, straight from Table 1
TX={0:dict(r=1,u=3,l=4,d=2),1:dict(r=2,u=1,l=3,d=4)};TZ={0:dict(r=3,u=1,l=2,d=4),1:dict(r=4,u=3,l=1,d=2)}
def outer(L,TX=TX,TZ=TZ):
    out=[]
    for x in range(L):
        for y in range(L):
            p=(x+y)%2
            for typ,T in (("X",TX),("Z",TZ)):
                out.append((typ,(x,y,T[p]["r"]),((x+1)%L,y,T[1-p]["l"])));out.append((typ,(x,y,T[p]["u"]),(x,(y+1)%L,T[1-p]["d"])))
    return out
def wiring():
    for L in (4,6,8):
        o=outer(L);inn=[]
        for x in range(L):
            for y in range(L):inn+=[("X",(x,y,1),(x,y,2)),("X",(x,y,3),(x,y,4)),("Z",(x,y,1),(x,y,3)),("Z",(x,y,2),(x,y,4))]
        al=o+inn;pairs={frozenset(l[1:]) for l in al};ends={}
        for t,a,b in o:
            for e in (a,b):ends.setdefault(e,[]).append(t)
        ok=all(sorted(v)==["X","Z"] for v in ends.values()) and len(ends)==4*L*L
        bad=0;by={(t,frozenset((a[:2],b[:2]))):(a,b) for t,a,b in o}
        for x in range(L):
            for y in range(L):
                c=[(x,y),((x+1)%L,y),((x+1)%L,(y+1)%L),(x,(y+1)%L)];ty="X" if (x+y)%2==0 else "Z"
                for t in "XZ":
                    E={q:[] for q in c}
                    for i in range(4):
                        for e in by[(t,frozenset((c[i],c[(i+1)%4])))]:E[e[:2]].append(e[2])
                    logical=[{1,3},{2,4}] if t=="X" else [{1,2},{3,4}];bond=[{1,2},{3,4}] if t=="X" else [{1,3},{2,4}]
                    bad+=sum(set(v) not in (logical if t==ty else bond) for v in E.values())
        # stabiliser rank of the W_square on L^2 qubits
        rows=[]
        for x in range(L):
            for y in range(L):
                m=0
                for q in ((x,y),((x+1)%L,y),((x+1)%L,(y+1)%L),(x,(y+1)%L)):m|=1<<(q[0]*L+q[1]+(0 if (x+y)%2==0 else L*L))
                rows.append(m)
        rk=0;rows=rows[:]
        while rows:
            p=rows.pop()
            if p:rk+=1;lb=p&-p;rows=[r^p if r&lb else r for r in rows]
        print("L=%d links %d distinct pairs %d, one X and one Z outer end per tetrahedron %s, wrong corners %d, toric degeneracy 2^%d"%(L,len(al),len(pairs),ok,bad,L*L-rk))
# ---------- toric code at order four on four full cells, wiring from the table
def P4(d):return on(4,{k-1:v for k,v in d.items()})
hc=-(P4({1:X,2:X})+P4({3:X,4:X})+P4({1:Z,3:Z})+P4({2:Z,4:Z}))
XL,ZL=P4({1:X,3:X}),P4({1:Z,2:Z});PA,PB=P4({1:X,2:X,3:X,4:X}),P4({1:Z,2:Z,3:Z,4:Z})
def cellbasis():
    w,u=np.linalg.eigh(hc);g=u[:,:2];e,v=np.linalg.eigh(g.T@ZL@g);g=g@v[:,::-1]
    if (g.T@XL@g)[0,1]<0:g[:,1]*=-1
    return w,g
def toricV(TXu,s0=(0,0)):
    c=[(0,0),(1,0),(1,1),(0,1)];num={q:i for i,q in enumerate(c)};V=[]
    for t,a,b in outer(6,TXu,TZ):
        if a[:2] in num and b[:2] in num:V.append((-1.,{num[a[:2]]:P4({a[2]:X if t=="X" else Z}),num[b[:2]]:P4({b[2]:X if t=="X" else Z})}))
    return V
def toric():
    w,g=cellbasis();print("h_c levels",{round(float(x),6):int((abs(w-x)<1e-9).sum()) for x in w})
    print("logical ops on ran P_c: |X_L-X|,|Z_L-Z|",abs(g.T@XL@g-X).max(),abs(g.T@ZL@g-Z).max())
    s=Sys([hc+2*2**.5*np.eye(16)]*4);[s.setbasis(i,g) for i in range(4)]
    W=kron(X,X,X,X);V={1:s.rot(toricV(TX))};H=s.bloch(V,4)
    print("links used",len(V[1])," non-scalar part of orders 1,2,3:",[scal(H[j]) for j in (1,2,3)])
    c=-np.trace(H[4]@W)/16;print("order 4: c=",c," 3881r2/2048=",3881*2**.5/2048," rest:",scal(H[4]+c*W))
    only={1:[x for x,(c_,d) in zip(V[1],toricV(TX)) if any(abs(m-abs(m)*0-m*0).sum() and not np.allclose(m,np.diag(np.diag(m))) for m in d.values())]}
    print("  only the X-links of the square:",len(only[1]),"links")
    for sv in (.2,.1,.05):
        h=s.exact(only,sv);ev=np.sort(np.linalg.eigvals(h).real);print("  X-links only s=%.2f splitting/s^4 = %.4f"%(sv,(ev[8:].mean()-ev[:8].mean())/sv**4))
    print("  all eight links of the square:")
    for sv in (.2,.1,.05):
        h=s.exact(V,sv)
        ev=np.sort(np.linalg.eigvals(h).real);print("  s=%.2f splitting/s^4 = %.4f"%(sv,(ev[8:].mean()-ev[:8].mean())/sv**4), " within-group spread/s^4 %.2g %.2g"%(np.ptp(ev[:8])/sv**4,np.ptp(ev[8:])/sv**4))
    bad={0:dict(r=1,u=4,l=3,d=2),1:dict(r=2,u=1,l=3,d=4)}             # wrong: up/left interchanged on even cells
    s2={1:s.rot(toricV(bad))};H=s.bloch(s2,4);print("WRONG wiring: order-4 coefficient of W:",-np.trace(H[4]@W)/16," other part",scal(H[4]+(-np.trace(H[4]@W)/16)*W))
    H=s.bloch(V,4)
# ---------- gadgets
LET={"X":X,"Z":Z,"1":I2,"Y":iY}
def gadget(nsp,strs,weights,g,kap,m,drop=None,nmax=None):
    K=[np.zeros((2,2))]*nsp;meds=[]
    for t,st in enumerate(strs):
        l=len(st)
        for e in itertools.product((1,-1),repeat=l-1):
            e=e+(1,)
            if np.prod(e)==kap[t]:meds.append((t,e))
    if drop is not None:meds.pop(drop)
    K=K+[np.diag([0,1.])]*len(meds);s=Sys(K)
    for i in range(nsp):s.setbasis(i,I2)
    V={}
    for a,(t,e) in enumerate(meds):
        for i,(q,c) in enumerate(strs[t]):
            d={nsp+a:X}
            if c!="1":d[q]=LET[c]
            V.setdefault(weights[t][i],[]).append((g[t]*e[i],d))
    H1=[(.37,{0:X,2:Z}),(-.21,{1:Z}),(.5,{3:X})];V.setdefault(m,[]);V[m]=V[m]+H1
    H=s.bloch(V,m)
    h1=sum(c*on(nsp,d) for c,d in H1);tgt=h1.copy();sig=[]
    from math import factorial,comb
    for t,st in enumerate(strs):
        l=len(st);M=on(nsp,{q:LET[c] for q,c in st if c!="1"});sig.append(M)
        r=l//2-1;tgt=tgt+kap[t]*(-1)**(l//2)*comb(2*r,r)//(r+1)*factorial(l)*2**(l-2)*g[t]**l*M
    return len(meds),[scal(H[j]) for j in range(1,m)],scal(H[m]-tgt),sig
def gadgets():
    A=[(0,"X"),(1,"X"),(2,"Z"),(3,"Z")];B=[(0,"Z"),(1,"X"),(2,"X"),(4,"X")];C=[(1,"Z"),(2,"Z"),(3,"Z"),(4,"1")]
    n,lo,er,sg=gadget(5,[A,C],[(1,)*4,(1,)*4],[.31,-.27],[1,-1],4);print("m=4, strings XXZZ1 and 1ZZZ(pad): mediators",n," anticommute:",abs(sg[0]@sg[1]+sg[1]@sg[0]).max()==0,"\n  lower orders",lo," order 4 error",er)
    n,lo,er,sg=gadget(5,[A,B],[(1,1,2,2),(3,1,1,1)],[.3,.25],[-1,1],6);print("m=6, weights (1,1,2,2),(3,1,1,1), strings XXZZ1,ZXX1X: mediators",n,"commute:",abs(sg[0]@sg[1]-sg[1]@sg[0]).max()==0,"\n  lower orders",lo," order 6 error",er)
    n,lo,er,sg=gadget(5,[A,C],[(1,)*4,(1,)*4],[.31,-.27],[1,-1],4,drop=0);print("WRONG (one mediator missing): lower orders",lo," order 4 error",er)
def cross():
    for eta in (1,-1):
        s=Sys([np.zeros((2,2))]*2+[np.diag([0,1.])]*2);[s.setbasis(i,I2) for i in (0,1)];g=.7
        V={1:[(g,{2:X,0:X}),(g*eta,{2:X,1:X}),(g,{3:X,0:Z}),(g,{3:X,1:Z})],2:[(2*g*g*eta,{0:X,1:X}),(2*g*g,{0:Z,1:Z})],4:[(-8*g**4*eta,{0:X,1:X}),(-8*g**4,{0:Z,1:Z})]}
        H=s.bloch(V,4);YY=-np.kron(iY,iY);print("eta",eta,"orders 1-3",[scal(H[j]) for j in (1,2,3)],"order 4 error",scal(H[4]-4*eta*g**4*YY))
        # split lemma with overlapping noncommuting strings: YYZ1 and 1XXZ -> A=XXZ,B=ZZ ; A=X,B=XZ
# ---------- one cell of 16 spins
def cell():
    s=spinsys(4);V1=link(0,1,JX)+link(2,3,JX)+link(0,2,JZ)+link(1,3,JZ);V2=[(-2.,{t:dot(0,1)}) for t in range(4)]
    V={1:s.rot(V1),2:s.rot(V2)};H=s.bloch(V,2);print("one cell, |H1|",abs(H[1]).max()," order 2 minus h_c non-scalar:",scal(H[2]-hc))
    ref=np.sort(np.linalg.eigvalsh(hc))
    for lam in (.02,.01,.005):
        h=s.exact(V,lam);ev=np.sort(np.linalg.eigvals(h).real);d=ev-ev.mean()-lam**2*(ref-ref.mean())
        print("  lam %.3f: max|levels-lam^2 h_c|/lam^3 = %.3f ; split of two lowest /lam^4 = %.3f"%(lam,abs(d).max()/lam**3,(ev[1]-ev[0])/lam**4))
    h=s.exact(V,.005);hs=h  # logical field at order lam^4: exact 2-dim low block by a second elimination
    H=s.bloch(V,4);w,u=np.linalg.eigh(H[2]);p=u[:,:2];q=u[:,2:];E0=w[0]
    e4=p.T@H[4]@p-p.T@H[3]@q@np.diag(1/(w[2:]-E0))@q.T@H[3]@p;print("  order-lam^4 logical field: X_L %.3f Z_L %.3f ; order 3 block non-scalar %.2g"%(np.trace(e4@p.T@XL@p)/2,np.trace(e4@p.T@ZL@p)/2,scal(p.T@H[3]@p)))
    V={1:s.rot(V1),2:[]};H=s.bloch(V,2);print("WRONG (no field correction): order 2 minus h_c non-scalar:",scal(H[2]-hc))
# ---------- chain A2-A1-B3-B1: inner X, outer X (sqrt s), inner Z ; s=0.3
def chain():
    s=spinsys(4);sv=.3;rs=sv**.5;V1=link(1,0,JX)+link(0,2,JX,rs)+link(2,3,JZ)
    wt=[1+sv,1,1+sv,1];V={1:s.rot(V1),2:s.rot([(-wt[t],{t:dot(0,1)}) for t in range(4)])};H=s.bloch(V,2)
    T=-(kron(X,X,I2,I2)+sv*kron(X,I2,X,I2)+kron(I2,I2,Z,Z));print("chain of four tetrahedra with an outer link: order 2 minus H_s:",scal(H[2]-T))
    for lam in (.02,.01,.005):
        h=s.exact(V,lam)/lam**2;print("  lam %.3f |Heff/lam^2 - H_s|/lam = %.3f"%(lam,scal(h-T)/lam))
# ---------- Fibonacci
def fib():
    ph=(1+5**.5)/2
    def run(sign,Lx=2,Ly=2,quiet=False):
        # honeycomb torus: cell (x,y), vertices A,B; edges 0:A-B same cell, 1:A(x,y)-B(x-1,y), 2:A(x,y)-B(x,y-1)
        E=lambda x,y,k:((x%Lx)*Ly+(y%Ly))*3+k;n=3*Lx*Ly
        verts=[]
        for x in range(Lx):
            for y in range(Ly):verts.append((E(x,y,0),E(x,y,1),E(x,y,2)));verts.append((E(x,y,0),E(x+1,y,1),E(x,y+1,2)))
        # hexagon: A(x,y) -0- B(x,y) -1- A(x+1,y) -2- B(x+1,y-1) -0- A(x+1,y-1) -1- B(x,y-1) -2- A(x,y)
        hexs=[]
        for x in range(Lx):
            for y in range(Ly):
                ring=[E(x,y,0),E(x+1,y,1),E(x+1,y,2),E(x+1,y-1,0),E(x+1,y-1,1),E(x,y,2)]
                vs=[("A",x,y),("B",x,y),("A",x+1,y),("B",x+1,y-1),("A",x+1,y-1),("B",x,y-1)]  # vertex i between ring[i-1], ring[i]
                legs=[]
                for i,(t,a,b) in enumerate(vs):
                    v=(E(a,b,0),E(a,b,1),E(a,b,2)) if t=="A" else (E(a,b,0),E(a+1,b,1),E(a,b+1,2))
                    r=[q for q in v if q not in (ring[i-1],ring[i])];assert len(r)==1,(i,v,ring);legs.append(r[0])
                hexs.append((ring,legs))
        ok=lambda a,b,c:(a+b+c)!=1
        G={0:1,3:ph**-.5,4:1/ph,5:1/ph,6:sign*ph**-2};N=1<<n
        conf=[c for c in range(N) if all(ok(*[(c>>q)&1 for q in v]) for v in verts)];pos={c:i for i,c in enumerate(conf)}
        d=[1,ph];Bs=[]
        for ring,legs in hexs:
            M=np.zeros((len(conf),)*2)
            for c in conf:
                e=[(c>>q)&1 for q in ring];l=[(c>>q)&1 for q in legs]
                base=c
                for q in ring:base&=~(1<<q)
                for f in itertools.product((0,1),repeat=6):
                    val=0
                    for sg in (0,1):
                        p=d[sg]
                        for i in range(6):
                            a=(l[i],e[i-1],e[i],sg,f[i],f[i-1])
                            if not(ok(l[i],e[i-1],e[i]) and ok(l[i],f[i-1],f[i]) and ok(sg,e[i],f[i]) and ok(sg,e[i-1],f[i-1])):p=0;break
                            p*=(d[e[i]]*d[f[i]])**.5*G[sum(a)]
                        val+=p
                    if val:
                        c2=base
                        for q,b in zip(ring,f):c2|=b<<q
                        if c2 in pos:M[pos[c2],pos[c]]=val/(1+ph*ph)
            Bs.append(M)
        P=Bs[0]
        for B in Bs[1:]:P=P@B
        print("  sign %+d, %dx%d torus, %d allowed: |B-B^T| %.1e |B^2-B| %.1e |[B,B']| %.1e trace %.8f"%(sign,Lx,Ly,len(conf),max(abs(B-B.T).max() for B in Bs),max(abs(B@B-B).max() for B in Bs),max(abs(Bs[0]@B-B@Bs[0]).max() for B in Bs),np.trace(P)))
    run(-1);run(+1);run(-1,3,2)
    # Pauli strings of B_p on 12 free qubits (6 ring, 6 legs)
    def T(a,b,c):return (a+b+c)!=1
    G={0:1,3:ph**-.5,4:1/ph,5:1/ph,6:-ph**-2};d=[1,ph]
    M={}
    B=np.zeros((4096,4096))
    for c in range(4096):
        e=[(c>>i)&1 for i in range(6)];l=[(c>>(6+i))&1 for i in range(6)]
        if not all(T(l[i],e[i-1],e[i]) for i in range(6)):continue
        for f in itertools.product((0,1),repeat=6):
            if not all(T(l[i],f[i-1],f[i]) for i in range(6)):continue
            val=0
            for sg in (0,1):
                if not all(T(sg,e[i],f[i]) for i in range(6)):continue
                p=d[sg]
                for i in range(6):p*=(d[e[i]]*d[f[i]])**.5*G[l[i]+e[i-1]+e[i]+sg+f[i]+f[i-1]]
                val+=p
            c2=(c>>6<<6)|sum(b<<i for i,b in enumerate(f));B[c2,c]=val/(1+ph*ph)
    cnt={0:0,2:0,4:0,6:0};lens=[];idx=np.arange(4096)
    pop=np.array([bin(i).count("1") for i in range(4096)])
    for xm in range(4096):
        v=B[idx^xm,idx].copy()
        if not abs(v).max()>1e-13:continue
        for i in range(12):
            v=v.reshape(-1,2,1<<i);v=np.stack([v[:,0]+v[:,1],v[:,0]-v[:,1]],1)
        v=v.ravel()/4096
        for zm in np.flatnonzero(abs(v)>1e-12):
            y=int(pop[xm&zm]);cnt[y]=cnt.get(y,0)+1;lens.append((y,int(pop[xm|zm])))
    print("  Pauli strings",len(lens),cnt)
    from collections import Counter
    c=Counter()
    for y,k in lens:
        if y==0:
            if k:c[k]+=1
        else:
            r=k-y;c[y+(r+1)//2+1]+=1;c[y+r//2+1]+=1
    c[3]+=2;print("  strings without Y",sum(c.values()),"max length",max(c)," lengths",dict(sorted(c.items())))
    print("  mediators for m=12:",sum(n*2**((k+k%2)-2) for k,n in c.items() if k>2))
    med=0;c2=dict(c)
    while max(c2)>4:
        n=Counter()
        for k,v in c2.items():
            if k<=4:n[k]+=v
            else:med+=v;n[(k+1)//2+1]+=v;n[k//2+1]+=v
        c2=n
    tot=med+sum(4*v for k,v in c2.items() if k>2);print("  halving route mediators:",tot)
if __name__=="__main__":
    for a in sys.argv[1:]:
        print("==",a,flush=True);{"links":links,"c":cpart,"wiring":wiring,"toric":toric,"gadgets":gadgets,"cross":cross,"cell":cell,"chain":chain,"fib":fib}[a]()
