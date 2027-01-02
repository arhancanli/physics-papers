# F(A) = -T log Tr e^{-beta H(A)} computed from the statement, on small tori, for arbitrary real phases A on the bonds.
# (1) two vertices, two edges, M = 1: the sets of filled orbitals, every moved charge gets its own phase; against (4) and (5) of the paper.
# (2) F(A) >= F(0) for random A: ring of four (M = 1, 2; all c in {0,1,-1}; broken vertices), torus 4x2 (M = 1, all classes of signs, K >= 0).
# (3) period h/2e, upper bound, and the false versions: K < 0, fermions, hop without the edge electron, one dimension, T = 50 t.
import numpy as np, itertools
from common import *
rng=np.random.default_rng(11); t=1.; lam=2*t
# ---------- (1) orbitals of a vertex: group 1, group 2, edge a, edge b (the idle orbital only makes the number even)
def orbital(phi,beta,tied=True):
    n=8; N=2**n; bit=lambda v,o: v*4+o; H=np.zeros((N,N),complex)     # two vertices v = 0,1; edge 0 joins them, edge 1 closes the ring and carries phi
    for s in range(N):
        for e in (0,1):
            A=phi*(e==1)
            for v,w,sg in ((0,1,1),(1,0,-1)):                         # a site electron goes from w to v; positive direction on edge e is w->v for (0,1)
                for f in (0,1):
                    if (s>>bit(v,f))&1 or not (s>>bit(w,f))&1: continue
                    q=s^(1<<bit(v,f))^(1<<bit(w,f)); ph=sg*A
                    if tied:
                        a,b=(s>>bit(v,2+e))&1,(s>>bit(w,2+e))&1
                        if a+b!=1: continue
                        q^=(1<<bit(v,2+e))^(1<<bit(w,2+e)); ph+=sg*A if b else -sg*A     # the edge electron also carries a charge
                    H[q,s]-=t*np.exp(1j*ph)
    assert abs(H-H.conj().T).max()<1e-14
    return np.exp(-beta*np.linalg.eigvalsh(H)).sum()
def ring2(phi,beta):
    S=splus(1); h=np.kron(S,S.T); z=0
    for c,w in (((a,b),p*q) for a,p in ((0,.5),(1,.25),(-1,.25)) for b,q in ((0,.5),(1,.25),(-1,.25))):
        X=(c[0]+c[1]*np.exp(1j*phi))*h; z+=w*np.exp(-beta*np.linalg.eigvalsh(-(lam/2)*(X+X.conj().T))).sum()**2
    return 16*z                                                       # four states of each of the two edges
r=max(abs(orbital(p,b)/ring2(p,b)-1) for p in (0,.3,1.1,np.pi/2,2.9) for b in (.4,1.5))
check(r<1e-12,"orbitals with one phase for every moved charge = formula with the phase A only, ten cases, relative difference %.0e"%r)
check(max(abs(orbital(p+np.pi,1.5)/orbital(p,1.5)-1) for p in (0,.3,1.1))<1e-12,"period pi in hbar/e, that is h/2e")
check(abs(orbital(np.pi,1.5,False)/orbital(0,1.5,False)-1)>.05,"control, must fail: a hop without the edge electron does not have the period h/2e")
# ---------- (2)
def lZ_blocks(n,bonds,hops,z3,cs,A,beta):                             # log Z_c(A) for many c, by sectors of S^3
    ph=np.exp(1j*np.asarray(A)); tot=None; zz=np.round(2*z3).astype(int)
    for m in np.unique(zz):
        ix=np.where(zz==m)[0]; h=np.array([x[np.ix_(ix,ix)] for x in hops]); out=[]
        for k in range(0,len(cs),128):
            X=np.einsum('kl,lij->kij',cs[k:k+128]*ph,h); out.append(np.linalg.eigvalsh(-(lam/2)*(X+np.conj(np.swapaxes(X,1,2)))))
        e=np.concatenate(out); w=-beta*e; top=w.max(1); q=top+np.log(np.exp(w-top[:,None]).sum(1)); tot=q if tot is None else np.logaddexp(tot,q)
    return tot
def F(l,logw,beta): v=2*l+logw; return -(v.max()+np.log(np.exp(v-v.max()).sum()))/beta
def build(n,bonds,M):
    S,z=group(M); sp=[site(S,x,n) for x in range(n)]; d=len(z); z3=sum(np.kron(np.kron(np.ones(d**x),z),np.ones(d**(n-1-x))) for x in range(n))
    return [sp[x]@sp[y].T for x,y in bonds],z3
ring=[(i,(i+1)%4) for i in range(4)]; C3=np.array(list(itertools.product((0,1,-1),repeat=4)),float); W3=np.log(np.prod(np.where(C3==0,.5,.25),1))
for M,nA in ((1,60),(2,12)):
    hops,z3=build(4,ring,M); worst=9; tw=[]
    for beta in (.5,2.):
        for lb in (-30.,0.):                                          # weight of a broken vertex relative to a good one
            cs=[];lw=[]
            for g in itertools.product((1,0),repeat=4):
                if lb<-9 and 0 in g: continue
                k=np.array([g[x]*g[y] for x,y in ring]); cs.append(C3*k); lw.append(W3+lb*(4-sum(g))-4*np.log(1+np.exp(lb))-2*(4-sum(g))*M*np.log(2.))
            cs=np.concatenate(cs); lw=np.concatenate(lw); u,inv=np.unique(cs,axis=0,return_inverse=True); inv=inv.ravel()
            lw=np.array([np.log(np.exp(lw[inv==i]).sum()) for i in range(len(u))])
            f0=F(lZ_blocks(4,ring,hops,z3,u,np.zeros(4),beta),lw,beta); f=lambda A: F(lZ_blocks(4,ring,hops,z3,u,A,beta),lw,beta)-f0
            worst=min([worst]+[f(rng.uniform(-np.pi,np.pi,4)) for _ in range(nA//4)])
            if lb<-9: tw.append((f([np.pi/2,0,0,0]),f([np.pi,0,0,0])))
    check(worst>-1e-10,"ring of four, M=%d, all c, with and without broken vertices: min F(A)-F(0) = %.2e, random A"%(M,worst))
    check(max(abs(x[1]) for x in tw)<1e-10 and min(x[0] for x in tw)>0,"ring of four, M=%d: F(pi)=F(0), F(pi/2)-F(0) = %s"%(M,["%.4f"%x[0] for x in tw]))
# torus 4x2
ix=lambda x,y:(x%4)+4*(y%2); B=[];bi={}
for x in range(4):
    for y in range(2): bi[0,x,y]=len(B); B.append((ix(x,y),ix(x+1,y))); bi[1,x,y]=len(B); B.append((ix(x,y),ix(x,y+1)))
faces=[(bi[0,x,y],bi[1,(x+1)%4,y],bi[0,x,(y+1)%2],bi[1,x,y]) for x in range(4) for y in range(2)]
tree=[];seen={0}
while len(seen)<8:
    for i,(a,b) in enumerate(B):
        if (a in seen)!=(b in seen): tree.append(i); seen|={a,b}
free=[i for i in range(16) if i not in tree]; cl=np.ones((512,16)); cl[:,free]=np.array(list(itertools.product((1,-1),repeat=9)))
fp=np.array([cl[:,list(p)].prod(1) for p in faces]).sum(0); hops,z3=build(8,B,1)
def curl(b): # uniform flux b through the eight faces is possible for b = 2 pi k/8
    A=np.zeros(16)
    for x in range(4):
        for y in range(2): A[bi[1,x,y]]=b*x
    for y in range(2): A[bi[0,3,y]]=-4*b*y
    return A
def lf(A,beta):  # free fermions in the place of the bosons, same signs
    h=np.zeros((512,8,8),complex)
    for l,(x,y) in enumerate(B): h[:,x,y]-=t*cl[:,l]*np.exp(1j*A[l]); h[:,y,x]-=t*cl[:,l]*np.exp(-1j*A[l])
    return np.logaddexp(0,-beta*np.linalg.eigvalsh(h)).sum(1)
beta=1.; z0=lZ_blocks(8,B,hops,z3,cl,np.zeros(16),beta); f0=lf(np.zeros(16),beta); cand=[rng.uniform(-np.pi,np.pi,16) for _ in range(300)]+[curl(2*np.pi*k/8) for k in (1,2,4)]
k4=beta*4/2*fp; fe=[F(lf(A,beta),k4,beta)-F(f0,k4,beta) for A in cand]; iw=np.argsort(fe)[:2]
check(min(fe)<-.05,"control, must fail: fermions in the place of the bosons, K=4t: F(A)-F(0) = %.3f"%min(fe))
tests=[cand[i] for i in iw]+[cand[0],cand[300],cand[302]]; ls=[lZ_blocks(8,B,hops,z3,cl,A,beta) for A in tests]
for K in (0.,1.,4.):
    v=[F(l,beta*K/2*fp,beta)-F(z0,beta*K/2*fp,beta) for l in ls]; check(min(v)>-1e-10,"torus 4x2, K=%g, 512 classes of signs: min F(A)-F(0) = %.3f (the same fields that lower F for fermions, uniform flux)"%(K,min(v)))
v=min(F(l,-beta*4*fp/2*1.,beta)-F(z0,-beta*4*fp/2,beta) for l in ls); check(v<-.01,"control, must fail: K=-4t: F(A)-F(0) = %.3f"%v)
def tw(p): A=np.zeros(16); A[[bi[0,x,y] for x in range(4) for y in range(2)]]=p/4; return A
for p in (.4,np.pi/2):
    lt=lZ_blocks(8,B,hops,z3,cl,tw(p),beta); d=F(lt,0*fp,beta)-F(z0,0*fp,beta); up=8*2*t*(1-np.cos(p/4))*2*.5
    check(0<d<=up,"torus 4x2, twist %.2f: 0 < F(phi)-F(0) = %.4f <= upper bound %.4f"%(p,d,up))
d=F(lZ_blocks(8,B,hops,z3,cl,tw(np.pi),beta),0*fp,beta)-F(z0,0*fp,beta); check(abs(d)<1e-9,"torus 4x2: F(pi)-F(0) = %.1e"%d)
h=.02; d=(F(lZ_blocks(8,B,hops,z3,cl,tw(np.pi/2),h),0*fp,h)-F(z0*0+lZ_blocks(8,B,hops,z3,cl,tw(0),h),0*fp,h)); check(abs(d)<1e-5,"control, must fail: at T=50t a twist costs nothing, F(pi/2)-F(0) = %.1e t"%d)
# ---------- (3) one dimension, K = 0: if one c_l = 0 the ring is open and does not feel phi
def chain(n,c,phi,beta):
    S=splus(1); hp=[site(S,x,n)@site(S,(x+1)%n,n).T for x in range(n if phi is not None else n-1)]; z3=sum(np.kron(np.kron(np.ones(2**x),[.5,-.5]),np.ones(2**(n-1-x))) for x in range(n))
    if not hp: return np.log(2.)
    cs=np.ones((1,len(hp))); cs[0,-1]=c; A=np.zeros(len(hp)); A[-1]=phi or 0.
    return lZ_blocks(n,None,hp,z3,cs,A,beta)[0]
beta=4.; op=[0.]+[2*chain(n,1,None,beta) for n in range(1,9)]; res=[]
for L in (4,6,8):
    rest=0
    for s in range(1,2**L):                                           # s: set of bonds with c = 0
        cut=[i for i in range(L) if (s>>i)&1]; rest+=.5**L*np.exp(sum(op[(cut[(j+1)%len(cut)]-cut[j]-1)%L+1]for j in range(len(cut))))
    z=lambda p: rest+.5**(L+1)*sum(np.exp(2*chain(L,c,p,beta)) for c in (1,-1)); res.append(-np.log(z(np.pi/2)/z(0))/beta)
check(res[0]>1.5*res[1]>2.25*res[2]>0,"control, must fail: one dimension, T=t/4, F(pi/2)-F(0) = %s for L=4, 6, 8 falls instead of growing"%["%.4f"%x for x in res])
end()
