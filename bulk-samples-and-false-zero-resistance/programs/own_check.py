# Own check by another discretisation: cell-centred finite volumes (one potential per cell, harmonic mean at faces, electrodes = surface patches or inner layers at one potential).
# Imports nothing from the other programs. Floating point. usage: ref_cells.py TASK...   tasks: square layers ball cool
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys, resource, time
from scipy.optimize import linprog
T0=time.time()
def peak():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
    if m>280: print("STOP memory %.0f"%m); sys.exit(3)
    return m
class Net:
    def __init__(s,N,h):
        s.N=N; s.h=h; s.nc=N[0]*N[1]*N[2]; s.id=np.arange(s.nc).reshape(N); a=[];b=[]
        for ax in range(3):
            lo=[slice(None)]*3; hi=[slice(None)]*3; lo[ax]=slice(0,-1); hi[ax]=slice(1,None); a.append(s.id[tuple(lo)].ravel()); b.append(s.id[tuple(hi)].ravel())
        s.a=np.concatenate(a); s.b=np.concatenate(b); s.ec=[]; s.en=[]; s.ne=0
    def patch(s,cells): s.ec.append(np.asarray(cells).ravel()); s.en.append(np.full(np.size(cells),s.ne)); s.ne+=1
    def layer(s,k,mask):   # metal layer of no thickness between cell planes k-1 and k, where mask is true
        lo=s.id[:,:,k-1][mask]; hi=s.id[:,:,k][mask]; cut=np.isin(s.a,lo)&np.isin(s.b,hi)&(s.b-s.a==1); s.a=s.a[~cut]; s.b=s.b[~cut]; s.patch(np.r_[lo,hi])
    def solve(s,x,C):      # x = ln rho per cell; C = columns of currents into the electrodes
        sg=np.exp(-x); n=s.nc+s.ne; ec=np.concatenate(s.ec); en=np.concatenate(s.en)+s.nc
        wf=2*s.h*sg[s.a]*sg[s.b]/(sg[s.a]+sg[s.b]); we=2*s.h*sg[ec]; p=np.r_[s.a,ec]; q=np.r_[s.b,en]; w=np.r_[wf,we]
        A=sp.coo_matrix((np.r_[w,w,-w,-w,[w.max()]],(np.r_[p,q,p,q,[n-1]],np.r_[p,q,q,p,[n-1]])),shape=(n,n)).tocsc()
        B=np.zeros((n,C.shape[1])); B[s.nc:]=C; U=sl.splu(A,permc_spec='MMD_AT_PLUS_A',options=dict(SymmetricMode=True),diag_pivot_thresh=0.).solve(B)
        D=U[p]-U[q]; fa=sg[s.b]/(sg[s.a]+sg[s.b]); nf=len(s.a)
        def grad(i,j):
            e=w*D[:,i]*D[:,j]; return np.bincount(s.a,e[:nf]*fa,s.nc)+np.bincount(s.b,e[:nf]*(1-fa),s.nc)+np.bincount(ec,e[nf:],s.nc)
        return U[s.nc:],grad
def vec(n,i,j): v=np.zeros(n); v[i]=1; v[j]=-1; return v
def square():
    print("SQUARE four contacts at the corners of a cube face, patches 1/8 x 1/8; blocks 1/8; smallest contrast with both readings zero")
    keep=None
    for m in (8,16):
        net=Net((m,m,m),1/m); q=m//8; t=net.id[:,:,-1]
        for a,b in ((0,0),(1,0),(1,1),(0,1)): net.patch(t[(slice(0,q),slice(m-q,m))[a],(slice(0,q),slice(m-q,m))[b]])
        I,J,K=np.indices((m,m,m)); blk=((I//q*8+J//q)*8+K//q).ravel(); nb=512; C=np.stack([vec(4,0,1),vec(4,3,2),vec(4,0,3),vec(4,1,2)],1)
        def ev(x):
            V,g=net.solve(x[blk],C); return np.array([C[:,1]@V[:,0],C[:,3]@V[:,2]]),np.stack([np.bincount(blk,g(0,1),nb),np.bincount(blk,g(2,3),nb)])
        x=np.zeros(nb); r0=ev(x)[0]; print("  mesh %d uniform cube: readings %.4f %.4f (unit rho/edge), not zero (control)"%(m,*r0)); r0=abs(r0).max()
        # derivative control
        y=np.random.default_rng(1).random(nb); d=np.random.default_rng(2).normal(size=nb); f=lambda s:ev(y+s*d)[0]; print("  derivative check: %.1e"%abs((f(1e-4)-f(-1e-4))/2e-4-ev(y)[1]@d).max())
        best=None; res=[]
        for start in (range(1,5) if m==8 else range(1)):   # first to a zero by smallest steps (Gauss-Newton), then lower the contrast with the zero kept (linear programs)
            x=keep.copy() if start==0 else np.random.default_rng(10+start).random(nb); r,Jm=ev(x)
            for it in range(80):
                dx=-np.linalg.lstsq(Jm/r0,r/r0,rcond=None)[0]; x=x+dx*min(1,.3/abs(dx).max()); x-=x.min(); r,Jm=ev(x)
                if abs(r/r0).max()<1e-9: break
            first=x.max(); de=.3; it=0
            while de>1e-3 and it<(500 if m==8 else 400):
                it+=1; Jn=Jm/r0; c=np.r_[np.zeros(nb),1.]; L=linprog(c,A_ub=sp.hstack([sp.eye(nb),-np.ones((nb,1))]).tocsr(),b_ub=-x,A_eq=np.c_[Jn,np.zeros(2)],b_eq=-r/r0,bounds=[(max(-de,-v),de) for v in x]+[(0,None)],method='highs')
                if L.status!=0: de/=2; continue
                xn=x+L.x[:nb]
                for _ in range(6):   # back to the zero
                    rr,JJ=ev(xn); ins=(xn>1e-9)&(xn<xn.max()-1e-9)
                    if abs(rr/r0).max()<1e-10: break
                    xn=np.maximum(xn-np.linalg.lstsq(JJ/r0,rr/r0,rcond=None)[0],0)
                if abs(rr/r0).max()<1e-8 and xn.max()<x.max()-1e-5: x,r,Jm=xn,rr,JJ; de*=1.2
                else: de/=2.5
            res.append(np.exp(x.max()-x.min())); 
            if best is None or x.max()<best.max(): best=x
        x=keep=best; r,Jm=ev(x); print("  starts:"," ".join("%.2f"%v for v in res))
        print("  mesh %d: contrast %.3f, readings/uniform %.1e, %d steps"%(m,np.exp(x.max()-x.min()),abs(r/r0).max(),it),flush=True)
        xs=x[np.random.default_rng(3).permutation(nb)]; print("  control, same blocks shuffled: %.2f of the uniform value"%abs(ev(xs)[0]/r0).max()); 
        if m==16:
            for d in (.05,.10,.20):
                e=[abs(ev(x+np.log(1+d*(2*np.random.default_rng(50+k).random(nb)-1)))[0]/r0).max() for k in range(20)]; print("  blocks changed at random by up to %.0f per cent: largest reading, median %.3f"%(100*d,np.median(e)))
        print("  peak %.0f MB, %.0f s"%(peak(),time.time()-T0),flush=True)
def push(net,free,f,L,x,steps=70):   # lowest value of the reading f=(i,j) for 0<=x<=L on the free cells: steps along the sign of the derivative
    V,g=net.solve(x,f); val=f[:,1]@V[:,0]; G=g(0,1); de=L/3
    for it in range(steps):
        xn=x.copy(); xn[free]=np.clip(x[free]-de*np.sign(G[free]),0,L); V,g=net.solve(xn,f); v=f[:,1]@V[:,0]
        if v<val-1e-12: x,val,G=xn,v,g(0,1); de=min(L,de*1.3)
        else: de/=2
        if de<1e-3*L: break
    return val,x
def layers():
    m=6; h=1/m; lseg=12; out=6; print("LAYERS bar 1 x 1, voltage layers 2 apart; lowest R A/(l rho_min) found by descent (several starts) for ordinary materials of contrast C")
    def best(mk,C,free,idx,seeds=3):
        b=1e9
        for sd in range(seeds):
            net=mk(); x=np.zeros(net.nc); fr=free(net); rng=np.random.default_rng(sd); L=np.log(C); x[fr]=0 if sd==0 else L*rng.random(fr.sum())
            fx=net.fix if hasattr(net,'fix') else None
            if fx is not None: x[fx[0]]=fx[1]
            n=net.ne; F=np.stack([vec(n,*idx[0]),vec(n,*idx[1])],1); b=min(b,push(net,fr,F,L,x)[0])
        return b/(lseg*h)
    def ideal(nhole):
        def mk():
            net=Net((m,m,2*out+lseg),h); mask=np.ones((m,m),bool)
            if nhole: mask[2:2+nhole,2:2+nhole]=False
            net.patch(net.id[0,0,0]); net.patch(net.id[m-1,m-1,-1]); net.layer(out,mask); net.layer(out+lseg,mask); return net
        return mk
    allf=lambda net: np.ones(net.nc,bool)
    for nh in (0,1,2):
        print("  ideal layers, uncovered part %d/36:"%(nh*nh),"  ".join("C=%g: %.4f"%(C,best(ideal(nh),C,allf,((0,1),(2,3)))) for C in (10,100,1000)),flush=True)
    def metal(q,cap):
        def mk():
            o=0 if cap else out; net=Net((m,m,2*o+lseg+2),h); k1=o; k2=o+lseg+1
            net.patch(net.id[0,0,0]); net.patch(net.id[m-1,m-1,-1] if not cap else net.id[0,0,-1]); net.patch(net.id[m-1,0,k1]); net.patch(net.id[m-1,0,k2]); cells=np.r_[net.id[:,:,k1].ravel(),net.id[:,:,k2].ravel()]; net.fix=(cells,np.log(q)); return net
        return mk
    def fr(net): f=np.ones(net.nc,bool); f[net.fix[0]]=False; return f
    for q in (.01,.1,1.,5.):
        print("  real metal layers, thickness 1/6, rho_metal=%g rho_min: in line %.4f | caps, voltage wire elsewhere on the cap %.4f | caps, voltage wire on the current wire %.4f   (C=1000)"%(q,best(metal(q,False),1000,fr,((0,1),(2,3))),best(metal(q,True),1000,fr,((0,1),(2,3))),best(metal(q,True),1000,fr,((0,1),(0,1)))),flush=True)
    print("  peak %.0f MB, %.0f s"%(peak(),time.time()-T0),flush=True)
def ball():
    rng=np.random.default_rng(777); n=0; c=np.zeros(4); M=250000
    def G(u,v): s=np.sqrt(np.clip((1-(u*v).sum(1))/2,1e-30,None)); return (1/s-2-np.log(s*(1+s)))/(4*np.pi)
    l=np.arange(1,4001); th=1.1; P=np.polynomial.legendre.legval(np.cos(th),np.r_[0,(2+1/l)*np.exp(-(l/900.)**2)])/(4*np.pi); u=np.array([[0,0,1.]]); v=np.array([[np.sin(th),0,np.cos(th)]]); print("BALL potential: closed form %.6f, series %.6f"%(G(u,v)[0],P))
    for rep in range(12):
        X=rng.normal(size=(4,M,3)); X/=np.linalg.norm(X,axis=2)[:,:,None]; g={(i,j):G(X[i],X[j]) for i in range(4) for j in range(i)}; d=sum(np.linalg.norm(X[i]-X[j],axis=1) for i in range(4) for j in range(i))/6; un=1/(2*np.pi*d)
        g.update({(j,i):w for (i,j),w in list(g.items())}); r1=(g[0,2]-g[0,3]-g[1,2]+g[1,3])/un; r2=(g[0,1]-g[0,3]-g[2,1]+g[2,3])/un; n+=M
        c+=[(abs(r1)<.1).sum(),(abs(r1)<.01).sum(),((abs(r1)<.1)&(abs(r2)<.1)&(abs(r1-r2)<.1)).sum(),((abs(r1)<.01)&(abs(r2)<.01)&(abs(r1-r2)<.01)).sum()]
    print("  %d random placements: one reading below 10 per cent %.4f, below 1 per cent %.5f; all readings below 10 per cent 1 in %.0f, below 1 per cent %d cases = 1 in %.0f; peak %.0f MB"%(n,c[0]/n,c[1]/n,n/c[2],c[3],n/max(1,c[3]),peak()),flush=True)
def cool():
    m=16; net=Net((m,m,m),1/m); t=net.id[:,:,-1]; q=2
    for a,b in ((0,0),(1,0),(1,1),(0,1)): net.patch(t[(slice(0,q),slice(m-q,m))[a],(slice(0,q),slice(m-q,m))[b]])
    I,J,K=np.indices((m,m,m)); w=np.zeros((m,m,m),int); corner=lambda a,b:(abs(I-a*(m-1))<q)&(abs(J-b*(m-1))<q)
    zA,zB=9,4; w[(abs(I-J)<=1)&((K==zA)|(K==zA+1))]=2; w[corner(0,0)&(K>=zA)]=2; w[corner(1,1)&(K>=zA)]=2; w[(abs(I+J-(m-1))<=1)&((K==zB)|(K==zB+1))]=3; w[corner(1,0)&(K>=zB)]=3; w[corner(0,1)&(K>=zB)]=3
    rim=((I<q)|(I>=m-q)|(J<q)|(J>=m-q))&(K>=m-q); mid=rim&~(corner(0,0)|corner(0,1)|corner(1,0)|corner(1,1)); w[mid]=1; w=w.ravel(); met=w>0
    C=np.stack([vec(4,0,1),vec(4,3,2),vec(4,0,3),vec(4,1,2),vec(4,0,2),vec(4,1,3)],1)
    def rd(lm,lw,y,wf=None):   # lm, lw = ln rho of matrix and wire metal; y = fixed section factor of the four rim wires
        x=np.where(met,0.,lm-lw)+np.where(w==1,y,0.)
        if wf is not None: x=x+wf
        V,_=net.solve(x,C); s=np.exp(lw); r=s*np.array([C[:,1]@V[:,0],C[:,3]@V[:,2],C[:,5]@V[:,4]]); return r,s*min(C[:,i]@V[:,i] for i in range(6)),s*max(C[:,i]@V[:,i] for i in range(6))
    f=lambda y:rd(np.log(1e10),0,y)[0][0]; lo,hi=-3.,5.; flo=f(lo)
    for _ in range(50):
        md=(lo+hi)/2; fm=f(md); lo,hi,flo=(md,hi,fm) if fm*flo>0 else (lo,md,flo)
    y=(lo+hi)/2; print("COOL cube with six wires (%.1f per cent of the volume) between four contacts at the corners of a face; section factor of the rim wires %.3f; readings at contrast 1e10: %.1e"%(100*met.mean(),np.exp(y),abs(rd(np.log(1e10),0,y)[0]).max()))
    print("  contrast matrix/wire : largest of all readings (unit rho_wire/edge), least two-wire resistance"); cs=10**np.arange(0,8.1,.5); F=[]
    for c in cs: r,a,b=rd(np.log(c),0,y); F.append(abs(r).max()); print("   %9.3g : %.3e  %.2f"%(c,F[-1],a))
    k=int(np.argmax(F)); print("  largest at contrast %.3g; beyond it falls with every step: %s"%(cs[k],all(F[i+1]<F[i] for i in range(k,len(F)-1))))
    # sample of fixed geometry: wire metal .05+.95T/300; matrix with a metal-insulator transition at 150 K, factor 1e5 within a few kelvin; above it RATIO times the wire metal's 300 K value
    for ratio in (0.,1.,1000.):   # 0: ordinary semiconductor exp(1500 K (1/T-1/300 K)), equal to the wire metal at 300 K
        if ratio==0: print("  matrix an ordinary semiconductor, equal to the wire metal at 300 K; T: the same columns")
        else: print("  matrix %g x wire metal above 150 K, x 1e5 below (step of width 1 K); T: largest reading (unit: wire metal at 300 K / edge), least two-wire, same with six wires off by up to 5 per cent"%ratio)
        wf=np.zeros(net.nc); fac=np.log(1+.05*np.array([1,-1,1])); 
        for a in (1,2,3): wf[w==a]=fac[a-1]
        old=None; mono=True
        for T in (300,250,200,170,160,155,153,151,150,149,147,145,140,120,100,90,80):
            lw=np.log(.05+.95*T/300); lm=1500*(1/T-1/300) if ratio==0 else np.log(ratio)+np.log(1e5)/(1+np.exp((T-150)/1.)); r,a,b=rd(lm,lw,y); r2,_,_=rd(lm,lw,y,wf); v=abs(r).max(); mono&=old is None or v<old; old=v; print("   %3d K  %.3e  %.2f  %.3e"%(T,v,a,abs(r2).max()))
        print("  falls at every step of the cooling: %s"%mono,flush=True)
    print("  peak %.0f MB, %.0f s"%(peak(),time.time()-T0),flush=True)
for a in sys.argv[1:]: {'square':square,'layers':layers,'ball':ball,'cool':cool}[a]()
