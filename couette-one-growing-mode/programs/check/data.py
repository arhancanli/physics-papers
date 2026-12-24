"""floating point: defect of the stored field in the FULL space (all complex Fourier modes, no symmetry used), near-null data, norms, symmetry, wall values"""
from core import *
def full_dual(lin,terms,Re,Q,Fp,y,w,Jm,pair=(),sub=(),L=0,N=0,skew=False):
    """functional e -> <lin,e> + Re*int f.e , f given by terms (sign,kind,A,B) of (V,D) arrays; dual norm over all modes, both parities; minus the functional sub (coefficients)"""
    nx,nz=2*L+2,2*N+2;fh=np.zeros((nx,nz,3,Q),complex)
    def phys(Z,c):
        l,n=(Z.shape[0]-1)//2,(Z.shape[1]-1)//2;B=np.zeros((nx,nz)+Z.shape[2:-1]+(c.stop-c.start,),complex);ip=np.arange(-l,l+1)%nx;iq=np.arange(-n,n+1)%nz;B[np.ix_(ip,iq)]=Z[...,c];r=np.fft.ifft2(B,axes=(0,1))*nx*nz;assert abs(r.imag).max()<1e-10*(1+abs(r.real).max());return r.real
    def grads(V,D): l,n=(V.shape[0]-1)//2,(V.shape[1]-1)//2;return [V*(1j*al*np.arange(-l,l+1))[:,None,None,None],D,V*(1j*ga*np.arange(-n,n+1))[None,:,None,None]]
    for q0 in range(0,Q,16):
        c=slice(q0,min(Q,q0+16));f=0.
        for sg,kind,A,B in terms:
            a=phys(A[0],c);g=np.stack([phys(G,c) for G in grads(*B)],2)       # g[x,z,d,i,y]
            f=f+sg*(np.einsum('xzdq,xzdiq->xziq',a,g) if kind==0 else np.einsum('xziq,xzdiq->xzdq',a,g))
        fh[...,c]=np.fft.fft2(f,axes=(0,1))/nx/nz
    V,D=lin;l0,n0=(V.shape[0]-1)//2,(V.shape[1]-1)//2;tot=0.;out={};PR=[0.]*len(pair);bym={}
    phi,phi1,psi=Fp[0][2:],Fp[1][2:],Fp[3][1:];Pp=(phi*w)@phi.T;P1=(phi1*w)@phi1.T;S0=(psi*w)@psi.T;E1=np.eye(len(phi));E2=np.eye(len(psi))
    for p in range(-L,L+1):
        for q in range(-N,N+1):
            f=Re*fh[p%nx,q%nz];a,b=al*p,ga*q;k2=a*a+b*b;ins=abs(p)<=l0 and abs(q)<=n0
            u,d=(V[p+l0,q+n0],D[p+l0,q+n0]) if ins else (np.zeros((3,Q)),np.zeros((3,Q)))
            f=f+k2*u                                   # pair with e, and d with de/dy
            if k2==0: g=[(psi*w)@f[i]+(Fp[4][1:]*w)@d[i] for i in (0,2)];gr=[E2,E2];kk=[(1,0),None]
            else:
                k=math.sqrt(k2);ex,ez=-1j*a/k2,-1j*b/k2;g=[(phi1*w)@(ex*f[0]+ez*f[2])+(phi*w)@f[1]+(Fp[2][2:]*w)@(ex*d[0]+ez*d[2])+(phi1*w)@d[1],(psi*w)@(-1j*b/k*f[0]+1j*a/k*f[2])+(Fp[4][1:]*w)@(-1j*b/k*d[0]+1j*a/k*d[2])];gr=[E1/k2+2*P1+k2*Pp,E2+k2*S0]
            for ty,(gg,G) in enumerate(zip(g,gr)):
                if k2==0: tt=1 if ty==0 else 2
                else: tt=ty
                # coefficient of the real symmetric basis function: e_hat=c*(...) ; its pairing is mult*Re(conj(c) gg)
                if sub is not None and tt<2:
                    tp=tt;l,n=abs(p),abs(q);j0=2-tp
                    h=np.zeros(len(gg),complex)
                    for j in range(j0,Jm+1):
                        v=sub.get((tp,l,n,j)) if sub else None
                        if v is not None: t=XZ(tp,l,n,j);c=(tc(t[0],l,1 if p>=0 else -1)*tc(t[1],n,1 if q>=0 else -1)) if l+n else 1.;h[j-j0]=v*c/abs(c)**2/mult(l,n)
                    gg=gg-h
                tot+=(gg.conj()@np.linalg.solve(G,gg)).real
                if tt<2 and p>=0 and q>=0: out[(tt,p,q)]=gg
    return math.sqrt(tot),out
def pairing(out,X):     # <functional, field X> from the coefficients at p,q>=0
    s=0.
    for (ty,l,n,j),x in X.items():
        t=XZ(ty,l,n,j);c=tc(t[0],l,1)*tc(t[1],n,1) if l+n else 1.;s+=x*mult(l,n)*(np.conj(c)*out[(ty,l,n)][j-2+ty]).real
    return s
def norms(C,Fp,w):
    """|u|^2 and int|u|^2 split by (l,n)"""
    g={};
    for (ty,l,n,j),x in C.items(): g.setdefault((ty,l,n,j%2),[]).append((j,x))
    o={};e=0.
    for (ty,l,n,_),jx in g.items():
        js=[a for a,_ in jx];x=np.array([b for _,b in jx]);k2=K2(l,n);f=lambda c:((x@Fp[c][js])**2)@w
        a,b=(f(2)/k2+2*f(1)+k2*f(0),f(0)+f(1)/k2) if ty==0 else (f(4)+k2*f(3),f(3));o[(l,n)]=o.get((l,n),0)+a/mult(l,n);e+=b/mult(l,n)
    return o,e
if __name__=='__main__':
    T0=time.time()
    for f in sys.argv[1:]:
        Re,C=load(DATA+f);L=max(k[1] for k in C);N=max(k[2] for k in C);J=max(k[3] for k in C);Jm=2*J+6;Q=(2*(J+2)+Jm+2)//2+2;y,w=gauss(Q);Fp=prof(Jm,y);yy=np.array([float(t.mid()) for t in y]);U=fourier(C,Fp,False,yy);u=fourier(C,Fp)
        a=np.arange(-L,L+1)*al;b=np.arange(-N,N+1)*ga;div=1j*a[:,None,None]*u[0][:,:,0]+u[1][:,:,1]+1j*b[None,:,None]*u[0][:,:,2]
        d,o=full_dual(u,[(1.,0,U,U)],Re,Q,Fp,yy,w,Jm,sub=None,L=2*L,N=2*N);nn,e=norms(C,Fp,w);n2=sum(nn.values())
        print('FILE %s Re %g unknowns %d (l,n,j)<=(%d,%d,%d) div %.1e defect(full space) %.4e |u_h| %.9f D %.8f L2norm sqrt(<u^2>/2) %.5f [%.0fs %.0fMB]'%(f,Re,len(C),L,N,J,abs(div).max(),d,n2**.5,1+n2/2,(e/2)**.5,time.time()-T0,mem()))
        s=lambda c:math.sqrt(sum(v for k,v in nn.items() if c(*k)));print('   x-dependent %.6f z-dependent %.6f  modes (0,1) %.4f (0,2) %.4f (1,0) %.4f (1,1) %.4f (1,2) %.4f mean %.4f'%(s(lambda l,n:l>0),s(lambda l,n:n>0),*[nn.get(k,0)**.5 for k in ((0,1),(0,2),(1,0),(1,1),(1,2),(0,0))]))
        if f!='solution.npz': continue
        q,psi,ah,bh=loadlow(DATA+'near_kernel.npz');print('   low vectors: support q',[max(k[i] for k in q) for i in (1,2,3)],'a^',[max(k[i] for k in ah) for i in (1,2,3)],'b^',[max(k[i] for k in bh) for i in (1,2,3)],'sizes',len(q),len(psi),len(ah),len(bh))
        print('   |<psi,F(u_h)>| %.2e'%abs(pairing(o,psi)))
        for nm,lin,tm,sub,oth in (('a',q,lambda X:[(1.,0,U,X),(1.,0,X,U)],ah,psi),('b',psi,lambda X:[(-1.,0,U,X),(1.,1,X,U)],bh,q)):
            X=fourier(lin,Fp);lx,nx_=[max(k[i] for k in lin) for i in (1,2)];LL,NN=L+lx,N+nx_;n0,oo=full_dual(X,tm(X),Re,Q,Fp,yy,w,Jm,sub=None,L=LL,N=NN);r,_=full_dual(X,tm(X),Re,Q,Fp,yy,w,Jm,sub=sub,L=LL,N=NN)
            print('   %s: |%s| %.6f |%s-%s^| %.4e mu %.10f |vector| %.7f [%.0fs %.0fMB]'%(nm,nm,n0,nm,nm,r,pairing(oo,oth),math.sqrt(sum(norms(lin,Fp,w)[0].values())),time.time()-T0,mem()))
        hi={k:x for k,x in C.items() if not inside(k,(10,15,34))};V,_=fourier(hi,Fp);nx,nz=96,144;m=0.
        for c in range(Q):
            B=np.zeros((nx,nz,3),complex);l,n=(V.shape[0]-1)//2,(V.shape[1]-1)//2;B[np.ix_(np.arange(-l,l+1)%nx,np.arange(-n,n+1)%nz)]=V[...,c];m=max(m,(np.fft.ifft2(B,axes=(0,1)).real**2).sum(2).max()**.5*nx*nz)
        print('   sup|u_h-u_l| on a grid (lower estimate) %.3e'%m)
