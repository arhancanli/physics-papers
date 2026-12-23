# Second set of tests, written separately, floating point.  usage: averages.py
# (1) screened vortices on the torus: (energy with block averages + field energy)/(pi k ln lambda);  (2) one vortex without field, smallest energy over all block
# averages of modulus at least rho = 0.7 outside a core of radius 8: slope per octave against 2 pi rho^2 ln 2;  (3) growth of discs for 3000 random clusters.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, math
passed=True
def setup(L,pos,lam,f):
    ft=np.zeros((L,L)); 
    for (i,j,d) in pos: ft[i%L,j%L]+=2*np.pi*d
    p=2*np.pi*np.arange(L)/L; ep=4-2*np.cos(p)[:,None]-2*np.cos(p)[None]; m2=lam**-2
    psi=np.fft.ifft2(np.fft.fft2(ft)/(ep+m2)).real; B=m2*psi
    # plaquette (i,j) has corners (i,j)..(i+1,j+1); bond1 (i,j)->(i+1,j), bond2 (i,j)->(i,j+1); curl a = a1(i,j)+a2(i+1,j)-a1(i,j+1)-a2(i,j)
    a1=psi-np.roll(psi,1,1); a2=-(psi-np.roll(psi,1,0))
    cur=a1+np.roll(a2,-1,0)-np.roll(a1,-1,1)-a2; assert abs(ft-cur-B).max()<1e-9 and abs(B.sum()-ft.sum())<1e-8
    A1,A2=-a1,-a2; id_=np.arange(L*L).reshape(L,L); x=id_.ravel()
    rows=[];cols=[];vals=[]
    N=2*L*L; G=sp.csr_matrix((np.r_[np.ones(N),np.r_[-np.exp(1j*A1.ravel()),-np.exp(1j*A2.ravel())]],(np.r_[np.arange(N),np.arange(N)],np.r_[x,x,np.roll(id_,-1,0).ravel(),np.roll(id_,-1,1).ravel()])),shape=(N,L*L))
    # blocks
    xs,ys=np.meshgrid(np.arange(L),np.arange(L),indexing='ij'); d=np.full((L,L),1e9)
    for (i,j,_) in pos:
        dx=abs((xs-i-.5+L/2)%L-L/2); dy=abs((ys-j-.5+L/2)%L-L/2); d=np.minimum(d,np.hypot(dx,dy))
    blk=[]
    def rec(i,j,b):
        if b>1 and (b>f*d[i:i+b,j:j+b].min() or b>L//8):
            h=b//2; [rec(i+p_,j+q,h) for p_ in(0,h) for q in(0,h)]
        else: blk.append((i,j,b))
    rec(0,0,L)
    R=[];C=[];V=[]
    for n,(i,j,b) in enumerate(blk):   # covariant average: transport from (i+s,j+t) to (i,j): first along direction 2, then 1. u_x ~ e^{iA}u_y
        ph1=np.r_[0,np.cumsum(A1[i:i+b-1,j])]; ph2=np.concatenate([np.zeros((b,1)),np.cumsum(A2[i:i+b,j:j+b-1],1)],1)
        ph=ph1[:,None]+ph2; R+= [n]*(b*b); C+=list(id_[i:i+b,j:j+b].ravel()); V+=list((np.exp(1j*ph)/b**2).ravel())
    Q=sp.csr_matrix((V,(R,C)),shape=(len(blk),L*L)); return G,Q,B,A1,A2,np.array([b for *_,b in blk])
def solve(G,Q,a,v0=None):
    D=(G.getH()@G); op=sl.LinearOperator(D.shape,matvec=lambda v:D@v+Q.getH()@(Q@v),dtype=complex)
    v,info=sl.cg(op,Q.getH()@a,x0=v0,rtol=1e-8,maxiter=6000); assert info==0
    return v,np.vdot(v,D@v).real+np.linalg.norm(a-Q@v)**2
def run(L,pos,lam,f,rho=None):
    G,Q,B,A1,A2,b=setup(L,pos,lam,f); k=abs(sum(p[2] for p in pos)); one=np.ones(L*L,complex); a=Q@one
    v,EE=solve(G,Q,a); cl=np.linalg.norm(G@one)**2; fe=lam**2/2*(B**2).sum(); out=[EE/2,cl/2,fe,(3.3/b).sum()]
    if rho is not None:
        aa=a*np.where(b>1,rho,.5)
        for it in range(60):
            v,E=solve(G,Q,aa,v); m=Q@v; mo=np.maximum(abs(m),1e-12); aa=np.where(b>1,m/mo*np.clip(mo,rho,1),m/mo*np.minimum(mo,1))
        out.append(E/2)
    return k,out
old={}
for L,lam in((32,4.),(64,8.),(128,16.),(256,32.)):
    c=L//2; s=L//4
    for nm,pos in(('1',[(c,c,1)]),('4far',[(c-s,c-s,1),(c+s-1,c-s,1),(c-s,c+s-1,1),(c+s-1,c+s-1,1)])):
        k,o=run(L,pos,lam,.25); e=o[0]+o[2]; t=np.pi*k*np.log(2)
        passed&=e/(np.pi*k*np.log(lam))>=1; print(f'(1) L={L} lam={lam:.0f} {nm:5s} (EE/2+field)/(pi k ln lam)={e/(np.pi*k*np.log(lam)):.3f} slope {(e-old[nm])/t if nm in old else float("nan"):.3f}'); old[nm]=e
def openD(N):
    E=sp.diags([np.ones(N-1),-np.ones(N-1)],[0,1],shape=(N-1,N)); I=sp.identity(N); return sp.vstack([sp.kron(E,I),sp.kron(I,E)]).tocsr()
def adv(N,f,rho,core=8.,its=40):
    c=(N-1)/2; X,Y=np.meshgrid(np.arange(N)-c,np.arange(N)-c,indexing='ij'); d=np.hypot(X,Y); u=np.exp(1j*np.arctan2(Y,X)).ravel(); idx=np.arange(N*N).reshape(N,N); blk=[]
    def rec(i,j,b):
        if b>1 and b>max(1,f*d[i:i+b,j:j+b].min()): h=b//2; [rec(i+p,j+q,h) for p in(0,h) for q in(0,h)]
        else: blk.append((i,j,b))
    rec(0,0,N); Rr=np.concatenate([np.full(b*b,n) for n,(i,j,b) in enumerate(blk)]); C=np.concatenate([idx[i:i+b,j:j+b].ravel() for i,j,b in blk]); V=np.concatenate([np.full(b*b,1./b**2) for *_,b in blk])
    Q=sp.csr_matrix((V,(Rr,C)),shape=(len(blk),N*N)).astype(complex); G=openD(N).astype(complex); dm=np.array([d[i:i+b,j:j+b].min() for i,j,b in blk]); far=dm>=core
    a=Q@u; v,E0=solve(G,Q,a); v,E=solve(G,Q,a*rho,v); Es=[E]
    aa=a*rho
    for it in range(its):
        m=Q@v; mo=np.maximum(abs(m),1e-12); aa=np.where(far,m/mo*np.clip(mo,rho,1),m/mo*np.minimum(mo,1)); v,E=solve(G,Q,aa,v); Es.append(E)
    # winding of the averages on a ring at radius 0.4 N
    ang=np.linspace(0,2*np.pi,65); lab=np.zeros((N,N),int)
    for n,(i,j,b) in enumerate(blk): lab[i:i+b,j:j+b]=n
    z=aa[lab[np.round(c+.4*N*np.cos(ang)).astype(int),np.round(c+.4*N*np.sin(ang)).astype(int)]]; w=np.angle(z[1:]/z[:-1]).sum()/2/np.pi
    return E0,Es[-1],Es[-2]-Es[-1],w
for f in(.25,.125):
    p=None
    for N in(64,128,256):
        E0,E,de,w=adv(N,f,.7); t=2*np.pi*np.log(2)
        print(f'(2) f={f} N={N}: vortex EE={E0:.3f}, adversary rho=.7: {E:.3f} (last step {de:.1e}, winding {w:.2f})'+('' if p is None else f' slopes: vortex/(2 pi ln2)={(E0-p[0])/t:.3f} adversary/(2 pi rho^2 ln2)={(E-p[1])/t/.49:.3f}')); passed&=abs(w-1)<.05 and (p is None or .95<(E-p[1])/t/.49<1.02); p=(E0,E)
rng=np.random.default_rng(3); w=9; R=40.; X,Y=np.meshgrid(np.arange(-R-15,R+16),np.arange(-R-15,R+16),indexing='ij'); wr=lambda z:(z+np.pi)%(2*np.pi)-np.pi
for tr in range(3000):
    n=rng.integers(1,5); r0=3.; q0=rng.uniform(3,14); P=rng.uniform(-q0,q0,(n,2)); dg=rng.choice([1,1,1,-1],n); D_=abs(dg.sum())
    if D_==0: continue
    ph=sum(d*np.arctan2(Y-q[1]-.01,X-q[0]-.01) for d,q in zip(dg,P)); dist=np.min([np.hypot(X-q[0],Y-q[1]) for q in P],0); cen=P.mean(0); ok=(dist>=r0)&(np.hypot(X-cen[0],Y-cen[1])<=R)
    e=sum((wr(np.diff(ph,axis=ax))**2*(np.take(ok,range(1,ok.shape[ax]),ax)&np.take(ok,range(ok.shape[ax]-1),ax))).sum() for ax in(0,1))
    w=min(w,e/(2*np.pi*D_*np.log((R-np.hypot(*(P-cen).T).max()-.5)/(n*(r0+.5)))))
print('(3) growth of discs, edge corrected: smallest ratio %.3f'%w)
passed&=w>=1
print('RESULT averages '+('ok' if passed else 'FAILED')); raise SystemExit(0 if passed else 1)
