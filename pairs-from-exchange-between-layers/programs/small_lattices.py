#!/usr/bin/env python3
"""Floating point. (1) Second-order constants of two rungs from exact levels, uniform and staggered rungs.
(2) Ring of four rungs (one-dimensional torus, closing sign -1), all sectors that occur: the infrared bound
for the words, with the wrong wave as control, and the leading term of the word."""
import numpy as np, itertools, math, resource
def ann(n):
    N=1<<n; out=[]
    for k in range(n):
        idx=np.arange(N); has=idx[(idx>>k)&1==1]
        sg=np.array([(-1)**bin(x&((1<<k)-1)).count('1') for x in has])
        M=np.zeros((N,N)); M[has^(1<<k),has]=sg; out.append(M)
    return out
# ---------- two rungs; modes 4R + (1u,1d,2u,2d); units J_b=2, J=8/3
c=ann(8); C=[x.T for x in c]; n=[C[i]@c[i] for i in range(8)]; I=np.eye(256)
def rung(R,U):
    a=4*R; J=8/3
    sz=[(n[a+2*l]-n[a+2*l+1])/2 for l in (0,1)]; sp=[C[a+2*l]@c[a+2*l+1] for l in (0,1)]
    SS=sz[0]@sz[1]+(sp[0]@sp[1].T+sp[0].T@sp[1])/2
    return J*SS+U*sum(n[a+2*l]@n[a+2*l+1] for l in (0,1))
Nt=sum(n); NR=[sum(n[4*R+k] for k in range(4)) for R in (0,1)]
hop=sum(C[k]@c[4+k]+C[4+k]@c[k] for k in range(4))
dg=np.diag(Nt).round().astype(int)
def low(H,N,k):
    i=np.where(dg==N)[0]; return np.linalg.eigvalsh(H[np.ix_(i,i)])[:k]
print("two rungs: K and D from exact levels, t=.01 (units J_b=2); formula in brackets")
for u in (0,.25,2/3,1.,1.3,2.):
    U=2*u; t=.01; K=2*t*t
    H=rung(0,U)+rung(1,U)-t*hop+1.0*Nt       # one pair costs 0: +J_b/2 per electron
    e0=low(H,0,1)[0]; e2=low(H,2,2); e4=low(H,4,1)[0]
    Ku=(e2[1]-e2[0]); Du=(e4+e0-(e2[0]+e2[1]))/K
    eps=(U+2)/2                              # staggered: rung 0 +eps, rung 1 -eps, second-order shift left out
    def site(R): return rung(R,U)-U/2*NR[R]+U/2*I
    Hs=site(0)+site(1)-t*hop+eps*(NR[0]-2*I)-eps*(NR[1]-2*I)
    # low states: (0|s,|s)... even rung {0,s}, odd rung {s,4}; number of pairs 1 (0,s) 2 {(s,s),(0,4)} 3 (s,4)
    b=-U/2-2; z=2*b
    a1=low(Hs,2,1)[0]-z; a2=low(Hs,4,2)-z; a3=low(Hs,6,1)[0]-z
    # in S3: states (-,-),(+,-)/(-,+),(+,+): D K = E(--)+E(++)-E(+-)-E(-+)
    Ds=(a1+a3-a2.sum())/K; d2=a2[1]-a2[0]
    # splitting: 2 sqrt((K/2)^2+(field/1)^2); field from second order B
    v=1/(2*u+3); fld=(4-(1+v))*t*t/2
    print("u=%.3f uniform K/K0 %.5f (1) D %.5f (%.5f) | staggered D %.5f (%.5f), splitting/K %.5f (%.5f)"%(u,Ku/K,Du,1-1/(2*(u+2)),Ds,(5+v-4/(u+2))/4,d2/K,math.hypot(K,fld)/K))
del c,C,n,hop
# ---------- ring of four rungs, original electrons; layer 1 modes bits, sector (N1,N2,Sz)
L=4; ell=3.
def states(N1,N2,sz2):
    out=[]
    for a in itertools.combinations(range(8),N1):
        for b in itertools.combinations(range(8),N2):
            s=sum(1 if k%2==0 else -1 for k in a)+sum(1 if k%2==0 else -1 for k in b)
            if s==sz2: out.append(sum(1<<k for k in a)|sum(1<<(8+k) for k in b))
    return np.array(sorted(out))
def mode(R,l,s): return 8*l+2*R+s
def app(ops,x):   # ops applied right to left: list of (mode, +1/-1)
    sg=1
    for m,d in reversed(ops):
        o=(x>>m)&1
        if (d==1)==(o==1): return None
        if bin(x&((1<<m)-1)).count('1')&1: sg=-sg
        x^=1<<m
    return x,sg
def mat(ops,A,B):  # operator from sector A to B
    ix={x:i for i,x in enumerate(B)}; M=np.zeros((len(B),len(A)))
    for j,x in enumerate(A):
        for co,o in ops:
            r=app(o,int(x))
            if r and r[0] in ix: M[ix[r[0]],j]+=co*r[1]
    return M
def ham(t,U,w=0.):
    u=U/2; v=1/(2*u+3); B=(3-v)/2; eps=(U+2)/2-.5*B*t*t   # one dimension: two neighbours instead of six
    eps+=w*t*t
    ops=[]
    for R in range(L):
        s=-1 if R==L-1 else 1     # (-1)^(L/2-1)=-1
        for l in (0,1):
            for sp in (0,1):
                a,b=mode(R,l,sp),mode((R+1)%L,l,sp); ops+=[(-t*s,[(a,1),(b,-1)]),(-t*s,[(b,1),(a,-1)])]
        m=lambda l,s: mode(R,l,s)
        for s1,s2 in ((0,1),(1,0)): ops.append((8/3/2,[(m(0,s1),1),(m(0,s2),-1),(m(1,s2),1),(m(1,s1),-1)]))
    def diag(x):
        e=0
        for R in range(L):
            o=[[(x>>mode(R,l,s))&1 for s in (0,1)] for l in (0,1)]
            e+=8/3*(o[0][0]-o[0][1])*(o[1][0]-o[1][1])/4+U*sum((q[0]-.5)*(q[1]-.5) for q in o)+(-1)**R*eps*(sum(map(sum,o))-2)
        return e
    return ops,diag
def eig(S,ops,diag):
    H=mat(ops,S,S)+np.diag([diag(int(x)) for x in S]); return np.linalg.eigh(H)
def ring(t,U):
    ops,diag=ham(t,U); G=states(4,4,0); E,V=eig(G,ops,diag); E0=E[0]; om=V[:,0]
    del V; others=min([eig(states(a,b,s),ops,diag)[0][0] for a,b,s in ((5,5,0),(3,3,0),(5,4,1),(3,4,1))])-E0
    kap=4*(1-math.exp(-2*ell)); i0=1-math.exp(-ell); vec={}
    for d,sec,mids in ((1,(5,5,0),None),(-1,(3,3,0),None)):
        F=states(*sec); ef,vf=eig(F,ops,diag); ef=ef-E0
        W=np.zeros((L,len(F))); S1=np.zeros((L,len(F)))
        # words (i,j,sign): creators (1u,2d)+,(2d,1u)-,(1d,2u)-,(2u,1d)+ ; annihilators are the adjoints
        cw=[((0,0),(1,1),1),((1,1),(0,0),-1),((0,1),(1,0),-1),((1,0),(0,1),1)]
        for i,j,sg in cw:
            if d==-1: i,j=j,i      # adjoint: (i j)* = j* i*
            sj=d*(1 if j[1]==0 else -1); Mid=states(4+d*(j[0]==0),4+d*(j[0]==1),sj); em,vm=eig(Mid,ops,diag); em=em-E0
            X=em[None,:]+1; Y=ef[:,None]/2; ker=np.exp(-Y*ell)*np.where(abs(X-Y)>1e-9,(1-np.exp(-(X-Y)*ell))/np.where(abs(X-Y)>1e-9,X-Y,1),ell)
            for R in range(L):
                a=vm.T@(mat([(1,[(mode(R,j[0],j[1]),d)])],G,Mid)@om); Bm=vf.T@mat([(1,[(mode(R,i[0],i[1]),d)])],Mid,F)@vm
                W[R]+=t*sg*((Bm*ker)@a)
        for R in range(L):
            u1,d1,u2,d2=[mode(R,l,s) for l in (0,1) for s in (0,1)]
            op=[(1/math.sqrt(2),[(u1,-1),(d2,-1)]),(-1/math.sqrt(2),[(d1,-1),(u2,-1)])]
            if d==1: op=[(co,[(b[0],1),(a[0],1)]) for co,(a,b) in op]
            x=mat(op,G,F)@om/2; occ=np.array([sum((int(y)>>k)&1 for k in (u1,d1,u2,d2)) for y in F]); x[occ==(4 if R%2==0 else 0)]=0; S1[R]=vf.T@x
        vec[d]=(ef,W,S1)
    res=[]
    for q in (0,1,2):
        ph=np.exp(2j*np.pi*q*np.arange(L)/L)/2
        X=sum(2*np.sum(abs(ph@W)**2/ef) for ef,W,_ in vec.values()); c=sum(np.vdot(ph@S,ph@W).real for _,W,S in vec.values())
        m=sum(np.sum(abs(ph@S)**2) for _,_,S in vec.values())
        bound=kap/(2*(1-math.cos(math.pi*q/2))) if q else float('nan'); res.append((q,X,bound,c*math.sqrt(2)/(t*kap),m))
    print("ring t=%.3f U/J=%.3f gap to other numbers/t^2 %.3f; |a| bound %.3f"%(t,U/(8/3),others/t**2,128*ell*i0*i0*t*t))
    for r in res: print("   q=%d pi/2: X=%.4f bound %.4f ; word/S1 correlation %.5f against %.5f"%r)
    X0=res[0][1]; print("   control: X at q=0 %.2f must exceed the bound of q=pi, %.3f: %s"%(X0,kap/4,X0>kap/4))
for t,U in ((.04,0.),(.02,0.)): ring(t,U)
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
