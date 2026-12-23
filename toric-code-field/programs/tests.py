# Tests on small systems by exact diagonalisation (floating point; not part of the proof): the toric code against the dual Ising model, every
# inequality used in the proof, and both programs against full diagonalisation.  usage: tests.py PROG1 PART ...   parts: dual spectrum sectors lemmas area rows local programs
import sys, itertools, time, os, subprocess
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
rng=np.random.default_rng(7); bad=[]; PROG1=os.path.abspath(sys.argv[1])
def check(name,ok,info=''): print(('ok   ' if ok else 'FAIL ')+name,info,flush=True); ok or bad.append(name)
def torus(L):
    v=lambda x,y:(x%L)+L*(y%L); E=[(v(x,y),v(x+1,y)) for y in range(L) for x in range(L)]+[(v(x,y),v(x,y+1)) for y in range(L) for x in range(L)]
    h=lambda x,y:v(x,y); u=lambda x,y:L*L+v(x,y)
    star=[(h(x,y),h(x-1,y),u(x,y),u(x,y-1)) for y in range(L) for x in range(L)]; plaq=[(h(x,y),u(x+1,y),h(x,y+1),u(x,y)) for y in range(L) for x in range(L)]
    return E,star,plaq,[h(x,0) for x in range(L)],[u(0,y) for y in range(L)]
def bits(n): return 1-2*((np.arange(1<<n)[None]>>np.arange(n)[:,None])&1).astype(np.int8)
def ising(n,E,c,g): # -sum c_e Z Z - g sum X, full space, sparse
    z=bits(n); d=-sum(ce*(z[a]*z[b]) for (a,b),ce in zip(E,c)).astype(float); i=np.arange(1<<n); g=np.broadcast_to(g,(n,)); M=sp.diags(d).tocsr()
    for k in range(n): M=M+sp.csr_matrix((np.full(1<<n,-float(g[k])),(i,i^(1<<k))),shape=M.shape)
    return M
def sectors(n,M): # even and odd part under the global flip, as matrices on 2^(n-1)
    N=1<<(n-1); A=M[:N,:N]; B=M[:N,N:][:,::-1]; return A+B,A-B
def low(M,k=2):
    if M.shape[0]<=600: return np.linalg.eigvalsh(M.toarray())[:k]
    return np.sort(sla.eigsh(M.tocsr(),k=k,which='SA',ncv=60,tol=1e-12)[0])
def seam(L,w): # couplings eta: sign on the bonds that cross the seam of direction 1 and/or 2
    e=np.ones(2*L*L,int); [e.__setitem__(L-1+L*y,w[0]) for y in range(L)]; [e.__setitem__(L*L+x+L*(L-1),w[1]) for x in range(L)]; return e
def dual():
    for L,h in ((2,.1),(2,.3),(2,.7),(3,.1),(3,.2),(3,.3)):
        E,st,pl,l1,l2=torus(L); m=len(E); z=bits(m); B=np.array([np.prod(z[list(p)],0) for p in pl]); W=np.array([np.prod(z[l],0) for l in (l1,l2)])
        H=sp.diags(-B.sum(0).astype(float)-h*z.sum(0)).tocsr(); i=np.arange(1<<m)
        for s in st: H=H+sp.csr_matrix((-np.ones(1<<m),(i,i^sum(1<<e for e in s))),shape=H.shape)
        key=((np.concatenate([B,W])<0)*(1<<np.arange(L*L+2))[:,None]).sum(0); ks,rep=np.unique(key,return_index=True); spec=[]; info=[]
        for r in rep:
            ev,_=sectors(L*L,ising(L*L,E,h*z[:,r],1.0)); s=np.linalg.eigvalsh(ev.toarray())-B[:,r].sum(); spec.append(s); info.append((s[0],int((B[:,r]<0).sum()),tuple(W[:,r])))
        spec=np.sort(np.concatenate(spec)); H2=H@H; mom=[H.diagonal().sum(),H2.diagonal().sum(),H2.multiply(H).sum(),H2.multiply(H2).sum()]; md=[(spec**k).sum() for k in (1,2,3,4)]
        sc=[(np.abs(spec)**k).sum() for k in (1,2,3,4)]; ab=[abs(a-b) for a,b in zip(mom,md)]; e1=max(a/b for a,b in zip(ab,sc)); print('     Tr H^k, k=1..4:',' '.join(f'{x:.6g}' for x in mom),'| absolute differences',' '.join(f'{x:.0e}' for x in ab)) # relative to Tr|H|^k, since Tr H = 0
        if L==2: e2=np.abs(np.linalg.eigvalsh(H.toarray())-spec).max()
        else: q=np.sort(sla.eigsh(H,k=6,which='SA',ncv=60,tol=1e-12)[0]); e2=np.abs(q-spec[:6]).max()
        E0=min(a for a,v,w in info if v==0); vort=min(a for a,v,w in info if v>0)
        check(f'duality L={L} h={h}: {len(rep)} sectors, dim {spec.size}',e1<1e-9 and e2<1e-8 and spec.size==1<<m,f'moments {e1:.0e} levels {e2:.0e}; lowest vortex sector - E0 = {vort-E0:.4f} (>= 4)'); check('  vortex bound',vort-E0>=4-1e-9)
def spectrum():
    print('  L  h/J   E(-+)-E(++)  E(--)-E(++)   next level: ++      -+       --     2*odd gap  (units J)')
    for h in (.1,.2,.25,.3,.4,.5):
        for L in (2,3,4):
            E=torus(L)[0]; o={}
            for w in ((1,1),(-1,1),(-1,-1)): M=ising(L*L,E,h*seam(L,w),1.0); ev,od=sectors(L*L,M); o[w]=(low(ev,2),low(od,1)[0])
            e0=o[1,1][0][0]; d=o[1,1][1]-e0; print(f'  {L}  {h:.2f}  {o[-1,1][0][0]-e0:.4e}   {o[-1,-1][0][0]-e0:.4e}   {o[1,1][0][1]-e0:.4f}  {o[-1,1][0][1]-e0:.4f}  {o[-1,-1][0][1]-e0:.4f}  {2*d:.4f}',flush=True)
            check(f'  pair bound, diamagnetic, L={L} h={h}',o[1,1][0][1]-e0>=2*d-1e-8 and min(o[-1,1][0][0],o[-1,-1][0][0])>=e0-1e-9)
def lemmas():
    r=9.; rf=9.
    for t in range(400):
        n=int(rng.integers(2,8)); E=[(int(rng.integers(0,k)),k) for k in range(1,n)]+[p for p in itertools.combinations(range(n),2) if rng.random()<.4]; c=rng.exponential(1,len(E))*10**rng.uniform(-1.5,1); g=rng.exponential(1,n)+.02
        for sgn in (0,1):
            cc=c*(rng.choice([-1,1],len(c)) if sgn else 1); ev,od=sectors(n,ising(n,E,cc,g)); a=np.linalg.eigvalsh(ev.toarray()); b=np.linalg.eigvalsh(od.toarray()); q=(a[1]-a[0])/abs(b[0]-a[0]) if len(a)>1 else 9
            if sgn: rf=min(rf,q)
            else: r=min(r,q)
    check('second even level >= 2 x odd gap on 400 random ferromagnetic graphs',r>=2-1e-7,f'min ratio {r:.6f}'); check('  control: the constant 2.1 is refuted by the same graphs',r<2.1); print(f'     information only: random signs, min ratio {rf:.6f} (no violation seen, so signs are no control)')
    # truncated even-even correlations: <Z_A e^{-tH} Z_B> - <Z_A><Z_B> <= sum over the walk recursion, tested through its rate and through the bound c(|A|)|B| max max, c(4)=4
    worst=9
    for t in range(60):
        n=int(rng.integers(4,7)); E=[(int(rng.integers(0,k)),k) for k in range(1,n)]+[p for p in itertools.combinations(range(n),2) if rng.random()<.4]; H=ising(n,E,rng.exponential(1,len(E)),rng.exponential(1,n)+.1).toarray(); w,V=np.linalg.eigh(H); p=np.abs(V[:,0]); z=bits(n).astype(float)
        A=sorted(rng.choice(n,4,replace=False)); Bs=sorted(rng.choice(n,int(rng.choice([2,4])),replace=False)); T=rng.exponential(1.); G=lambda S,R:(V.T@(np.prod(z[list(S)],0)*p))@(np.exp(-T*(w-w[0]))*(V.T@(np.prod(z[list(R)],0)*p)))
        tr=G(A,Bs)-(np.prod(z[A],0)*p)@p*((np.prod(z[Bs],0)*p)@p); sub=lambda S:[s for k in (1,3) for s in itertools.combinations(S,k)]
        bd=4*len(Bs)*max(G((a,),(b,)) for a in A for b in Bs)*max(G(a,b) for a in sub(A) for b in sub(Bs)); worst=min(worst,(bd-tr)); 
        if tr<-1e-10: check('truncated correlation nonnegative',False)
    check('truncated even-even bound, 60 cases',worst>=-1e-11,f'smallest slack {worst:.2e}')
def quad(f,a,b,m=24): x,w=np.polynomial.legendre.leggauss(m); return (b-a)/2*sum(wi*f((a+b)/2+(b-a)/2*xi) for xi,wi in zip(x,w))
def area(): # -ln<prod_R X> >= sum_{x in R} int_0^h m_x(h')^2 dh'/h', + boundary of strength h
    S=[(i,j) for j in range(3) for i in range(3)]; E=[(a,b) for a in range(9) for b in range(a) if abs(S[a][0]-S[b][0])+abs(S[a][1]-S[b][1])==1]; nb=[4-sum(a in e for e in E) for a in range(9)]; z=bits(9)
    def gs(h): M=ising(9,E,[h]*len(E),1.0)-sp.diags(h*(np.array(nb)[:,None]*z).sum(0)); w,v=sla.eigsh(M.tocsr(),k=1,which='SA',tol=1e-13); return np.abs(v[:,0])
    for h in (.15,.3,.5,1.):
        p=gs(h); 
        for R in ((4,),(4,5),(3,4,5),(4,5,7,8),tuple(range(9))):
            lhs=-np.log(p[np.arange(512)^sum(1<<x for x in R)]@p); rhs=quad(lambda u:(lambda q:sum(((z[x]*q)@q)**2 for x in R))(gs(u))/u,0,h,12); check(f'area inequality h={h} |R|={len(R)}',lhs>=rhs-1e-9,f'{lhs:.5f} >= {rhs:.5f}')
def rows(): # E(-+) - E(++) >= 2 L int_0^h min_i G(i,0)^2 dh'; log-convexity of column correlations
    for L in (3,4):
        E=torus(L)[0]; z=bits(L*L)
        def G(h): w,v=sla.eigsh(ising(L*L,E,[h]*len(E),1.0).tocsr(),k=1,which='SA',tol=1e-12,ncv=40); p2=v[:,0]**2; return np.array([[(z[0]*z[x+L*y])@p2 for y in range(L)] for x in range(L)])
        for h in (.3,.5,.8):
            e=[low(sectors(L*L,ising(L*L,E,h*seam(L,w),1.0))[0],1)[0] for w in ((1,1),(-1,1))]; r=2*L*quad(lambda u:G(u)[:,0].min()**2,0,h,8); check(f'row inequality L={L} h={h}',e[1]-e[0]>=r-1e-9,f'{e[1]-e[0]:.5f} >= {r:.5f}')
            g=G(h); F=g.sum(1); F=np.append(F,F[0]); check('  column correlations log-convex, axis value largest',all(F[i]**2<=F[i-1]*F[i+1]+1e-12 for i in range(1,L)) and (g[:,[0]]>=g-1e-12).all())
def local(): # trace distance of the reduced states on a 2x2 block of sites (an even operator algebra) between loop sectors; seams outside the block
    print('  trace distance of the reduced density matrices of the block of four sites, sectors -+ / -- against ++')
    for h in (.1,.2,.3,.5):
        for L in (3,4):
            E=torus(L)[0]; n=L*L; blk=[0,1,L,L+1]; rest=[k for k in range(n) if k not in blk]; rho=[]
            for w in ((1,1),(-1,1),(-1,-1)):
                ev=sectors(n,ising(n,E,h*seam(L,w),1.0))[0]; a,v=sla.eigsh(ev.tocsr(),k=1,which='SA',tol=1e-12,ncv=40); f=np.concatenate([v[:,0],v[::-1,0]])/2**.5; T=np.transpose(f.reshape((2,)*n),[n-1-k for k in blk]+[n-1-k for k in rest]).reshape(16,-1); rho.append(T@T.T)
            d=[np.abs(np.linalg.eigvalsh(r-rho[0])).sum() for r in rho[1:]]; print(f'  h={h} L={L}: {d[0]:.3e} {d[1]:.3e}',flush=True)
def sectors_ineq(): # every loop sector against the sector (1,1) on the 3 x 3 torus: star products of all 512 sets, all strings of one edge, and two-point functions
    L=3; n=9; E=torus(L)[0]; z=bits(n); i=np.arange(512); worst=[9,9]
    for h in (.1,.25,.3,.5,1.,2.5):
        o={}
        for w in ((1,1),(-1,1),(1,-1),(-1,-1)):
            v=np.linalg.eigh(ising(n,E,h*seam(L,w),1.0).toarray())[1][:,0]; v=np.abs(v); o[w]=(np.array([v[i^R]@v for R in range(512)]),np.array([[(z[a]*z[b])@(v*v) for b in range(n)] for a in range(n)])) # the ground vector is positive in every sector
        for w in o: worst[0]=min(worst[0],(o[w][0]-o[1,1][0]).min()); worst[1]=min(worst[1],(o[1,1][1]-np.abs(o[w][1])).min())
    check('star products: sector w >= sector (1,1), 512 sets, 6 fields',worst[0]>=-1e-9,f'smallest difference {worst[0]:.1e}'); check('|<Z_x Z_y>_w| <= <Z_x Z_y>_(1,1)',worst[1]>=-1e-9,f'smallest difference {worst[1]:.1e}')
def programs(): # both programs against full diagonalisation, and the formula for two sites
    H=os.path.dirname(os.path.abspath(__file__)); PY=[sys.executable,'-I','-B']; C={'two':[(0,0),(-1,0)],'plus5':[(0,0),(1,0),(-1,0),(0,1),(0,-1)],'square9':[(i,j) for i in range(-1,2) for j in range(-1,2)]}
    def exact(S,g,a):
        n=len(S); E=[(p,q) for p in range(n) for q in range(p) if abs(S[p][0]-S[q][0])+abs(S[p][1]-S[q][1])==1]; nx=[4-sum(p in e for e in E) for p in range(n)]; z=bits(n).astype(float); M=ising(n,E,[1.]*len(E),g).toarray(); w,V=np.linalg.eigh(M); p=np.abs(V[:,0]); iz=S.index((0,0)); iw=S.index((-1,0))
        x=np.linalg.solve(M-(w[0]+a)*np.eye(1<<n)+1e3*np.outer(p,p),(np.array(nx)@z)*p); P=lambda v:(v+v[np.arange(1<<n)^(1<<iw)])/2; return 2*(z[iz]*x)@P(p)/(p@P(p))
    for name,g,a in (('two','5','1.5'),('plus5','4','1.3'),('plus5','7','6.5'),('square9','4','1.9'),('square9','7/2','0.4')):
        f=eval(g); ex=exact(C[name],f,float(a)); l=subprocess.run(PY+[H+'/clusters.py',f'{name}:{g}'],capture_output=True,text=True).stdout; f1=subprocess.run([PROG1],input=l,capture_output=True,text=True,env={**os.environ,'SHIFTS':str(round(float(a)*1e6))}).stdout
        r1=subprocess.run(PY+[H+'/bounds.py'],input=f1,capture_output=True,text=True).stdout; r2=subprocess.run(PY+[H+'/flow2.py',f'{name}:{g}:{a}'],capture_output=True,text=True).stdout; b=[float(r.split('flowcut<= ')[1].split()[0]) for r in (r1,r2)]
        ok=all(ex-1e-9<=q<=ex+3e-6 for q in b)
        if name=='two': s=(4*f*f+1)**.5; hand=6*(1+s-2*f)/(s-1-float(a)); ok=ok and abs(hand-ex)<1e-9
        check(f'{name}, J/h={g}, a={a}: flow with cut',ok,f'diagonalisation {ex:.8f}, program 1 {b[0]:.8f}, program 2 {b[1]:.9f}')
for q in sys.argv[2:]: t0=time.time(); print('==',q); globals()[{'sectors':'sectors_ineq'}.get(q,q)](); print(f'   {time.time()-t0:.0f}s',flush=True)
print('RESULT','ALL TESTS PASSED' if not bad else 'FAILED '+'; '.join(bad))
