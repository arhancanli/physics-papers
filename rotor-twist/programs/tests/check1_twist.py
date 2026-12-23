# First internal check, own program, written without looking at the other programs.  T = 0.  Memory below 450 MB, one thread.
# usage: check1_twist.py 1 (inequality (2.3)), 2 (inequality (3.3)), 3 (Gaussian domination).  Offset charges q are tried as well; the paper claims nothing about them.
# Every operator here has the form  H[M] = (U/2) sum (n_x-q)^2 + sum_xy conj(u_x) M_xy u_y  (compression to |n|<=Q, compression of the PRODUCT conj(u_x)u_y).
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, scipy.optimize as so, resource, sys, time
np.random.seed(20261223); J=1.0; T0=time.time()
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>590: print("ABORT memory",m); sys.exit(1)
    return m
ring4=(4,[(0,1),(1,2),(2,3),(3,0)])
t2x2=(4,[(0,1),(1,0),(2,3),(3,2),(0,2),(2,0),(1,3),(3,1)])           # 2x2 torus, double bonds
def tor42():
    b=[]
    for y in (0,1):
        for x in range(4): b.append((x+4*y,(x+1)%4+4*y)); b.append((x+4*y,x+4*(1-y)))
    return (8,b)
class Sec:
    """charges in [lo,hi]^V, total N (None: all)"""
    def __init__(s,V,lo,hi,N=0):
        s.V=V;s.lo=lo;s.hi=hi;m=hi-lo+1
        cur=np.zeros((1,0),dtype=np.int8);
        for k in range(V):
            cur=np.concatenate([np.concatenate([cur,np.full((len(cur),1),a,np.int8)],1) for a in range(lo,hi+1)])
            if N is not None:
                S=cur.sum(1).astype(int); r=V-k-1; cur=cur[(S+r*hi>=N)&(S+r*lo<=N)]
        w=m**np.arange(V)[::-1]; code=(cur.astype(np.int64)-lo)@w; o=np.argsort(code); s.n=cur[o];s.code=code[o];s.w=w;s.D=len(o);s.hops={}
    def hop(s,x,y):      # conj(u_x) u_y : n_y+1, n_x-1
        if (x,y) not in s.hops:
            ok=np.nonzero((s.n[:,x]>s.lo)&(s.n[:,y]<s.hi))[0]
            to=np.searchsorted(s.code,s.code[ok]-s.w[x]+s.w[y]); s.hops[(x,y)]=(to.astype(np.int32),ok.astype(np.int32))
        return s.hops[(x,y)]
    def up(s,x):
        if ('u',x) not in s.hops:
            ok=np.nonzero(s.n[:,x]<s.hi)[0]; s.hops[('u',x)]=(np.searchsorted(s.code,s.code[ok]+s.w[x]),ok)
        return s.hops[('u',x)]
    def mat(s,U,M,q=0.,w=None):
        d=(U/2)*((s.n-q)**2).sum(1)+np.trace(M).real
        r=[np.arange(s.D)];c=[np.arange(s.D)];v=[d.astype(complex)]
        for x in range(s.V):
            for y in range(s.V):
                if x!=y and abs(M[x,y])>1e-14:
                    a,b=s.hop(x,y); r.append(a);c.append(b);v.append(np.full(len(a),M[x,y]))
        if w is not None:                                             # - J Re <w,u>
            for x in range(s.V):
                a,b=s.up(x); r+= [a,b]; c+=[b,a]; v+=[np.full(len(a),-J/2*np.conj(w[x])),np.full(len(a),-J/2*w[x])]
        return sp.csr_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(s.D,s.D))
    def low(s,U,M,q=0.,w=None,vec=False):
        H=s.mat(U,M,q,w)
        if s.D<500:
            e,v=np.linalg.eigh(H.toarray()); return (e[0],v[:,0]) if vec else e[0]
        e,v=sl.eigsh(H,k=1,which='SA',tol=1e-9,v0=getattr(s,'v0',np.ones(s.D))+0j); s.v0=v[:,0]+1e-3
        return (e[0],v[:,0]) if vec else e[0]
def lap(g,A):
    V,b=g; D=np.zeros((V,V),complex)
    for (x,y),a in zip(b,A): D[x,x]+=1;D[y,y]+=1;D[x,y]-=np.exp(1j*a);D[y,x]-=np.exp(-1j*a)
    return D
def Mrhs(l,V,U,f=1.0):
    l=np.maximum(l,0); l1=l[0]
    with np.errstate(all='ignore'): t=np.where(l>1e-13,1-np.sqrt(np.maximum(1-l1/np.where(l>1e-13,l,1),0)),0)
    return J*l1*V/2-f*np.sqrt(J*U/2)*(np.sqrt(l)*t).sum()
C=None
PART=sys.argv[1] if len(sys.argv)>1 else '1'
if PART=='1':
  # ---------- 1. (M)
  print("== 1. (M): ratio bound/exact, must be <= 1; control: 1.3 x bound must exceed 1 somewhere")
  worst=0
  for name,g,Qs in (("ring4",ring4,{0.05:9,0.2:7,1.0:6,3.0:5}),("2x2 double",t2x2,{0.05:10,0.2:8,1.0:6,3.0:5})):
      for U,Q in Qs.items():
          V=g[0]; S=Sec(V,-Q,Q,0); E0=S.low(U,J/2*lap(g,np.zeros(len(g[1]))))
          def rat(A):
              D=lap(g,A); l=np.linalg.eigvalsh(D); 
              if l[0]<1e-3: return 0.
              return -Mrhs(l,V,U)/(S.low(U,J/2*D)-E0)
          best=0;nb=len(g[1])
          for k in range(6 if nb>4 else 3):
              A0=np.random.uniform(-np.pi,np.pi,nb)*(1 if k>1 else .5) 
              r=so.minimize(rat,A0,method='Nelder-Mead',options=dict(maxfev=160,xatol=1e-3,fatol=1e-5))
              if r.fun<best: best=r.fun;Ab=r.x
          if best<0:
              S1=Sec(V,-Q,Q,1); D=lap(g,Ab); eN=[S.low(U,J/2*D),S1.low(U,J/2*D)]; S2=Sec(V,-Q+1,Q-1,0)
              conv=abs((S2.low(U,J/2*D)-S2.low(U,J/2*lap(g,np.zeros(nb))))-(eN[0]-E0))
              print(f"{name:11s} U/J={U:4.2f} Q={Q} dim={S.D}: max bound/exact={-best:.4f} l1={np.linalg.eigvalsh(D)[0]:.3f} E(A)-E(0)={eN[0]-E0:.4f} (N=1 minus N=0: {eN[1]-eN[0]:.3f}) cut change {conv:.1e}")
              worst=max(worst,-best)
          else: print(f"{name:11s} U/J={U:4.2f}: bound never positive in the search")
  g=tor42(); V=8; S=Sec(V,-2,2,0)
  for U in (0.6,1.0,1.5):
      E0=S.low(U,J/2*lap(g,np.zeros(16)))
      def rat(A):
          D=lap(g,A); l=np.linalg.eigvalsh(D); return 0. if l[0]<1e-3 else -Mrhs(l,V,U)/(S.low(U,J/2*D)-E0)
      tw=np.array([np.pi/4 if k%2==0 else 0. for k in range(16)]); best=rat(tw);b0=best
      r=so.minimize(rat,tw+.2*np.random.randn(16),method='Nelder-Mead',options=dict(maxfev=70)); best=min(best,r.fun)
      print(f"4x2 double  U/J={U:4.2f} Q=2 dim={S.D}: twist pi {-b0:.4f}, search max {-best:.4f}, mem {mem():.0f} MB, {time.time()-T0:.0f}s",flush=True); worst=max(worst,-best)
  print(f"RESULT (M) worst {worst:.4f} ; x1.3 = {1.3*worst:.4f} -> control {'FAILS as it must' if 1.3*worst>1 else 'does not fail'}")
# ---------- 2. (*)
if PART=='2':
  print("== 2. (*): needed cost / allowed cost, adversarial over A, t, U; must be <= 1, with allowed/1.3 it must exceed 1")
  def star(g,S,U,E0,p,nA):
      A=p[:nA]; t=np.abs(p[nA:]); D=lap(g,A); l,v=np.linalg.eigh(D); l=np.maximum(l,0)
      W=(v*(J*l*t*(1-t/2)))@v.conj().T; e=S.low(U,J/2*D-W); c=(t*np.sqrt(J*U*l/2)).sum()
      return 0. if c<1e-6 else -(E0-e)/c
  wst=0
  for name,g,lst in (("ring4",ring4,((0.3,4),(1.,3),(3.,3),(6.,2),(12.,2))),("2x2 double",t2x2,((1.,3),(3.,3),(8.,2),(16.,2)))):
      for U,Q in lst:
          nb=len(g[1]); S=Sec(g[0],-Q,Q,0); E0=S.low(U,J/2*lap(g,np.zeros(nb))); best=0
          for k in range(4):
              p0=np.concatenate([np.random.uniform(-np.pi,np.pi,nb)*(k%3)/2,np.random.uniform(0,1,g[0])**(1+k%2)])
              r=so.minimize(lambda p:star(g,S,U,E0,p,nb),p0,method='Nelder-Mead',options=dict(maxfev=220,adaptive=True))
              if r.fun<best: best=r.fun;pb=r.x
          S1=Sec(g[0],-Q,Q,1); r1=-star(g,S1,U,E0,pb,nb)
          print(f"{name:11s} U/J={U:5.2f} Q={Q}: max needed/allowed {-best:.4f} (same point N=1: {r1:.4f}) t={np.round(np.abs(pb[nb:]),2)}",flush=True); wst=max(wst,-best,r1)
  print(f"RESULT (*) worst {wst:.4f}; allowed/1.3 gives {1.3*wst:.4f} -> {'FAILS as it must' if 1.3*wst>1 else 'does not fail'}; {time.time()-T0:.0f}s mem {mem():.0f}")
# ---------- 3. Gaussian domination with gauge field and shift, offsets q
if PART!="3": print(f"END {time.time()-T0:.0f}s"); sys.exit()
print("== 3. inf over (A, h=D_A psi) of E_q(A,h)-E_q(0): L-BFGS with exact gradient")
def gd(g,S,U,q,E0,p):
    V,b=g; nb=len(b); A=p[:nb]; psi=p[nb:nb+V]+1j*p[nb+V:]; D=lap(g,A); w=D@psi
    e,f=S.low(U,J/2*D,q,w,True); val=e+J/2*np.vdot(psi,w).real-E0
    # one- and two-point functions
    m=np.array([np.vdot(f[a],f[bb]) for a,bb in (S.up(x) for x in range(V))])          # <u_x>
    G=np.zeros(p.shape)
    for k,(x,y) in enumerate(b):
        a,c=S.hop(x,y); cor=np.vdot(f[a],f[c])                                             # <conj u_x u_y>
        dD=-1j*np.exp(1j*A[k])                                                             # d Delta_xy /dA
        quad=J/2*2*(dD*cor).real
        lin=-J*((np.conj(psi[x])*dD*m[y]).real+(np.conj(psi[y])*np.conj(dD)*m[x]).real)    # -J Re<psi,dDelta u>
        con=J/2*2*(np.conj(psi[x])*dD*psi[y]).real
        G[k]=quad+lin+con
    dw=-J*(D@m)+J*(D@psi); G[nb:nb+V]=dw.real; G[nb+V:]=dw.imag
    return val,G
two=(2,[(0,1),(1,0)])
for name,g,lo,hi,q,Us in (("ring4 q=0",ring4,-3,3,0.,(1.,4.,12.)),("2x2 q=0",t2x2,-2,2,0.,(3.,8.)),("ring4 q=1/2",ring4,-2,3,.5,(1.,4.,12.,40.)),("2x2 q=1/2",t2x2,-2,3,.5,(2.,8.,40.))):
    for U in Us:
        V=g[0];nb=len(g[1]); S=Sec(V,lo,hi,None); E0=S.low(U,J/2*lap(g,np.zeros(nb)),q); mn=9;
        p=np.random.randn(nb+2*V)*.5; e=1e-5; v0,G=gd(g,S,U,q,E0,p); d=np.random.randn(len(p)); num=(gd(g,S,U,q,E0,p+e*d)[0]-gd(g,S,U,q,E0,p-e*d)[0])/2/e
        for k in range(5):
            p0=np.concatenate([np.random.uniform(-np.pi,np.pi,nb)*(k%2+.2),np.random.randn(2*V)*(.3+.4*k)])
            r=so.minimize(lambda p:gd(g,S,U,q,E0,p),p0,jac=True,method='L-BFGS-B',options=dict(maxiter=40)); mn=min(mn,r.fun)
        print(f"{name:12s} U/J={U:5.1f}: min found {mn:+.2e}  (gradient check {abs(num-G@d):.1e}) {time.time()-T0:.0f}s",flush=True)
print("control: reference E(A,0) instead of E(0) (flux pi through ring 4): inf over h must be negative")
for U in (1.,4.):
    g=ring4;S=Sec(4,-3,3,None);A=np.array([np.pi,0,0,0]);EA=S.low(U,J/2*lap(g,A));mn=9
    for k in range(4):
        def f(p): v,G=gd(g,S,U,0.,EA,np.concatenate([A,p])); return v,G[4:]
        mn=min(mn,so.minimize(f,np.random.randn(8),jac=True,method='L-BFGS-B',options=dict(maxiter=60)).fun)
    print(f"U/J={U}: inf_h E(A,h)-E(A,0) = {mn:+.4f}")
print("generic offset, momenta k=1,2,3 only (no proof covers this case, a violation is possible but not forced)")
for U in (6.,12.,30.):
    g=ring4; S=Sec(4,-2,2,None); M0=J/2*lap(g,np.zeros(4)); a=Sec(4,-2,2,0).low(U,M0); b=Sec(4,-2,2,1).low(U,M0); qc=(b-a)/U    # E_1(q)-E_0(q)=b-a-U q
    for fr in (.5,.98):
        q=fr*qc; E0=S.low(U,M0,q); mn=9
        for amp in (.02,.05,.1,.2):
            for k in (1,2,3):
                p=np.zeros(12); ph=np.exp(1j*np.pi/2*k*np.arange(4))*amp; p[4:8]=ph.real;p[8:]=ph.imag; v,_=gd(g,S,U,q,E0,p); mn=min(mn,v/amp**2)
        r=so.minimize(lambda p:gd(g,S,U,q,E0,p),p,jac=True,method='L-BFGS-B',options=dict(maxiter=40))
        print(f"ring4 q={q:.4f} (edge {qc:.4f}) U/J={U}: smallest [E(h)-E(0)]/amp^2 = {mn:+.4f}, search min {r.fun:+.2e}",flush=True)
print(f"END {time.time()-T0:.0f}s, max memory {mem():.0f} MB")
