# compare the matrix L[i,j] of op.py (block, theta=2, small cut) with the matrix-free operator of fields.py on the same finite set of functions (no pads needed: compare <L_c z_j,z_i>)
import sys,os;os.environ['CUT']='2,3,8'
import op as op2,fields as fr,numpy as np
cfg=dict(cut=(2,3,8),Lam=40.,kappa=.05,c=60.,theta=2.,s=[.9244,.9429,-4.2058,10.5561,-6.8495],smax=1.6013)
S=op2.Sys(cfg);L,D,_,_=S.inblock();A,B=[op2.dual({k:v for k,v in op2.load(op2.DATA+'fold.npz',key)[1].items() if op2.inside(k,cfg['cut'])},S) for key in ('x','q')];a,b=S.on(A),S.on(B);L=L+np.eye(S.n)+2*np.outer(a,b);K=.5*(D+D.T)+.95*np.eye(S.n)+np.outer(a,b)+np.outer(b,a)
jm=S.jx+2;T=fr.Sp(max(S.L1,2),max(S.N1,3),jm,max(S.L1,2),max(S.N1,3),jm,64,64,3*jm+12);R0,_,o=fr.load(fr.H+'fold.npz',('x','q'));ul=fr.fit(fr.cut(o['x'],(2,3,8)),T.L,T.N,jm);ql=fr.fit(fr.cut(o['q'],(2,3,8)),T.L,T.N,jm);rng=np.random.default_rng(3);worst=0.
def field(v):
    X=np.zeros(ul.shape)
    for (ty,l,n,p),(js,U) in S.U.items(): X[ty,l,n,js]+=v[S.ix[(ty,l,n,p)]]@U
    return X
def gram(X,Y):
    s=0.
    for ty in (0,1):
        for p in (0,1):
            js=np.arange(p,jm+1,2);B_=T.gram(p,js)
            for l in range(T.L+1):
                for n in range(T.N+1):
                    if fr.types(ty,l,n,p): ok=js>=2-ty;i=js[ok];G=fr.Gm(ty,T.k2[l,n],T.mu[l,n],np.eye(len(js)),B_)[np.ix_(ok,ok)];s+=X[ty,l,n,i]@G@Y[ty,l,n,i]
    return s
for _ in range(4):
    v,w=rng.normal(size=(2,S.n));V,W=field(v),field(w);g=np.zeros(ul.shape)
    for i in range(0,len(T.y),8):
        c=slice(i,i+8);U,GU=T.phys(ul,c,True);P,GP=T.phys(V,c);T.proj(R0*(np.einsum('ydab,ydiab->yiab',U,GP)+np.einsum('ydab,ydiab->yiab',P,GU)),c,g)
    val=gram(V,W)+(g*W).sum()+2*gram(ql,V)*gram(ul,W);worst=max(worst,abs(val-w@L@v)/abs(val));sym=gram(V,V)*.95+0.
    g=(g*V).sum();worst=max(worst,abs(sym+g+2*gram(ql,V)*gram(ul,V)-v@K@v)/abs(g))
print('RESULT small OK: block %d, largest relative difference of <L_c v,w> and of the symmetric form between op.py and fields.py: %.1e'%(S.n,worst));assert worst<1e-10
