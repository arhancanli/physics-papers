#!/usr/bin/env python3
# Bloch vectors |xi| <= xi0: diffusive stability (D1, D2) near xi = 0.  V = (Phi + chi_xi) alpha + W, <Psi,W> = 0, Phi = (d1 U, d2 U) exact kernel,
# Psi exact left kernel, chi_xi = -L_0^{-1} N_xi Phi; L_xi = L_0 + N_xi - |xi|^2 DD in the real Fourier basis, N_xi = -2 DD diag(xi.G).
# alpha' = -|xi|^2 E alpha + <Psi,(N_xi-|xi|^2 DD)W>;  energy |alpha|^2 + mu <W,PW>.   usage: near0.py OUT.npz XI0 KB KE KR kappa
import sys,os,time,resource,numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import stab
from stab import *
def main():
    o=Data(sys.argv[1]); xi0=float(sys.argv[2]); KB,KE,KR=[int(x) for x in sys.argv[3:6]]; kap=float(sys.argv[6]); t0=time.time(); Z=o.Z
    R=modes(KR); q0=(R*R).sum(1)+R[:,0]*R[:,1]; ne=int((q0<=KE*KE).sum()); nb=int((q0<=KB*KB).sum()); nr=len(R); E=R[:ne]
    gx,gy=cart(R,o.k); g=[gx,gy]; q=o.k2*q0; UU={tuple(m):(x,y) for m,x,y in zip(Z['m'].tolist(),Z['u'],Z['v'])}; dU=float(Z['r']);Lu=float(Z['Lu']);Lv=float(Z['Lv'])
    uh=np.array([UU.get(tuple(m),(0.,0.)) for m in E.tolist()]); inE={tuple(m) for m in E.tolist()}
    cu=sum(abs(x[0])*(1+o.k2*(m[0]**2+m[1]**2+m[0]*m[1])) for m,x in UU.items() if m not in inE); cv=sum(abs(x[1])*(1+o.k2*(m[0]**2+m[1]**2+m[0]*m[1])) for m,x in UU.items() if m not in inE)
    eu=(dU+Lu+cu)*1.0001; ev=(dU+Lv+cv)/s*1.0001                       # l1 bounds of (1+|G|^2)|U-Ubar_E| (scaled v): bound |G_j|, |G_j G_i| parts
    dPhi=2*np.hypot(eu,ev); dNPhi=2*2*np.hypot(eu,D*ev); dDPhi=2*np.hypot(eu,D*ev)      # Frobenius over j=1,2 (factor 2 >= sqrt 2)
    ie=np.r_[np.arange(ne),nr+np.arange(ne)]; ib=np.r_[np.arange(nb),nr+np.arange(nb)]; ieb=np.r_[np.arange(nb),ne+np.arange(nb)]
    DR=np.r_[np.ones(nr),np.full(nr,D)]; qR=np.r_[q,q]; HR=np.r_[q+1,s*s*d*(q+1)]
    def op(r,qm):
        X=o.M(r,qm,False); n_,m_=len(r),len(qm); I=np.minimum(n_,m_); i=np.arange(I); X[i,i]-=c; X[n_+i,i]+=sig*c/s; return X
    nc=1 if o.lat else 2; Phi=np.stack([np.r_[g[j][:ne]*uh[:,0],g[j][:ne]*uh[:,1]/s] for j in range(nc)],1)
    pos={tuple(m):i for i,m in enumerate(E.tolist())}; neg=np.array([pos[(-m[0],-m[1])] for m in E.tolist()]); neg=np.r_[neg,ne+neg]
    # numerical left kernel (exactly odd) and chi (exactly even): GMRES with a dense block |G| <= KB as preconditioner, products by FFT
    from scipy.sparse.linalg import gmres,LinearOperator
    nf=2*int(abs(E).max())+o.R+4; nf+=nf%2; gg=np.arange(-o.R,o.R+1)%nf; FA,FB=np.zeros((nf,nf)),np.zeros((nf,nf)); np.add.at(FA,np.ix_(gg,gg),o.A); np.add.at(FB,np.ix_(gg,gg),o.B); FA,FB=np.fft.rfft2(FA),np.fft.rfft2(FB); e0,e1=E[:,0]%nf,E[:,1]%nf; dE=(DR*qR)[ie]
    def cv(H_,x): y=np.zeros((nf,nf)); y[e0,e1]=x; return np.fft.irfft2(np.fft.rfft2(y)*H_,(nf,nf))[e0,e1]
    LN=op(E[:nb],E[:nb]); LN[np.arange(2*nb),np.arange(2*nb)]-=dE[ieb]; PhN=np.zeros_like(Phi); PsN=PhN.copy(); PhN[ieb]=Phi[ieb]
    X=np.linalg.svd(LN.T)[2][-nc:].T; X=X@np.linalg.inv(Phi[ieb].T@X); PsN[ieb]=X; PsN=(PsN-PsN[neg])/2; BN=np.linalg.inv(LN-kap*PhN[ieb]@PsN[ieb].T); del LN
    def lin_(x,tr):
        h,k_=x[:ne],x[ne:]
        if tr: return np.r_[-c*h+sig*c/s*k_-cv(FA,4*h+sig/s*k_),-cv(FB,4*s*h+sig*k_)]-dE*x-kap*PsN@(PhN.T@x)
        w_=cv(FA,h)+s*cv(FB,k_); return np.r_[-c*h-4*w_,sig/s*(c*h-w_)]-dE*x-kap*PhN@(PsN.T@x)
    def pre(x,tr): y=-x/np.maximum(dE,1.); y[ieb]=(BN.T if tr else BN)@x[ieb]; return y
    def solve(b_,tr):
        X=np.zeros_like(b_); n_=2*ne; op_=LinearOperator((n_,n_),matvec=lambda x:lin_(x.ravel(),tr)); M_=LinearOperator((n_,n_),matvec=lambda x:pre(x.ravel(),tr))
        for j in range(b_.shape[1]):
            for _ in range(4): X[:,j]+=gmres(op_,b_[:,j]-lin_(X[:,j],tr),rtol=1e-12,restart=40,maxiter=4,M=M_)[0]
        return X
    Psi=solve(-kap*PsN,True); Psi=Psi@np.linalg.inv(Phi.T@Psi); Psi=(Psi-Psi[neg])/2
    NN=[-2*np.r_[g[j],D*g[j]] for j in (0,1)]; chi=[solve(-(NN[j][ie][:,None]*Phi),False) for j in (0,1)]; chi=[(x+x[neg])/2 for x in chi]
    # residuals on R, rounding, tails, table errors
    nMF=(np.sqrt(ne)*np.sqrt((o.A**2).sum())*(4+sig/s)+np.sqrt(ne)*np.sqrt((o.B**2).sum())*(4*s+sig)+np.sqrt(ne)*c*(1+sig/s))*(1+1e-9)     # Frobenius bound of the block R x E of M
    shE=np.floor(np.sqrt(q0[:ne])+1e-9).astype(int); shE=np.r_[shE,shE]; mus=[o.mu(KR-s_-1) for s_ in range(KE+1)]
    def outR(x): return sum(fro(x[shE==s_])*mus[s_] for s_ in range(KE+1) if (shE==s_).any())*(1+1e-9)     # rows |G'| > KR of M x: shell s of x meets only |G'-G| > KR-s-1
    def big_mul(x,tr):                                                       # M x (rows R, columns E) or M^T x, in blocks of rows
        y=np.empty((2*nr,x.shape[1]))
        for i in range(0,nr,200):
            r_=np.arange(i,min(i+200,nr)); J_=np.r_[r_,nr+r_]; X_=o.M(E,R[r_],False).T if tr else o.M(R[r_],E,False); h=len(r_); lo=r_[r_<ne]
            if tr: X_[lo-i,lo]-=c; X_[lo-i,ne+lo]+=sig*c/s
            else: X_[lo-i,lo]-=c; X_[h+lo-i,lo]+=sig*c/s
            y[J_]=X_@x
        return y
    big=nMF
    ext=lambda x: (lambda y: (y.__setitem__(ie,x),y)[1])(np.zeros((2*nr,nc)))
    def res(x,rhs): y=big_mul(x,False)-(DR*qR)[:,None]*ext(x); y=y+(ext(rhs) if rhs is not None else 0); return y,(gam(2*ne)*(big+D*q[:ne].max())+o.epsM)*fro(x)*1.001+outR(x)+4*U*fro(y)
    yp=big_mul(Psi,True)-(DR*qR)[:,None]*ext(Psi); resPsi=fro(yp)+(gam(2*ne)*(big+D*q[:ne].max())+o.epsM)*fro(Psi)*1.001+outR(Psi)
    rc=[res(chi[j],NN[j][ie][:,None]*Phi) for j in (0,1)]; resChi=[fro(y)+e for y,e in rc]
    print('modes %d %d %d residuals Psi %.1e Chi %.1e %.1e, |Phi| %.3f |Psi| %.3f dPhi %.1e, time %.0f'%(nb,ne,nr,resPsi,*resChi,fro(Phi),fro(Psi),dPhi,time.time()-t0),flush=True)
    # form for B = L_0 - kap Phi^ Psi^T
    m=0.5; f=form(o,(0.,0.),0.,[(0.,0.)],KB,KB+(42 if o.lat else 22),m,rank=(kap*np.r_[Phi[:nb],Phi[ne:ne+nb]],np.r_[Psi[:nb],Psi[ne:ne+nb]]),tailm=m,full=True); print('form B ok',f['ok'],f['why'],'|dP| %.2e err %.1e'%(f.get('nXa',0),f.get('err',0)),flush=True)
    if not f['ok']:
        for mm in (0.4,0.2,0.05,0.): print(mm,posdef(f['F'],mm+f['err'])) if 'F' in f else None
        print('RESULT near0 FAIL form'); return
    P=f['P']; nP=f['nXa']+1; PT=np.r_[np.ones(nr),np.full(nr,s*s/sig)]; hi=1/np.sqrt(HR)
    def PH(y):                                                               # H^{-1/2} P y for y on R (2nr x k)
        z=PT[:,None]*y; z[ib]=P@y[ib]; return hi[:,None]*z
    nuN=2*D/(s*np.sqrt(d))*1.0001; nuD=D/(s*np.sqrt(d))*1.0001; b2=nP/m*1.0001; pad=1+1e-9
    dPe=b2*resPsi; gmat=Phi.T@Psi-np.eye(nc); eg=fro(gmat)+gam(2*ne)*fro(Phi)*fro(Psi)+dPhi*fro(Psi)+(fro(Phi)+dPhi)*dPe; assert eg<.5
    dPsi=dPe+(fro(Psi)+dPe)*eg/(1-eg); dchi=[nP/m*(resChi[j]+dNPhi) for j in (0,1)]
    he=hi[ie][:,None]; HE=np.sqrt(HR[ie])[:,None]; De=DR[ie][:,None]
    pp=fro(he*NN[0][ie][:,None]*Psi)*pad+nuN*dPsi; p0=fro(he*De*Psi)*pad+nuD*dPsi; nchi=[fro(HE*chi[j])*pad for j in (0,1)]
    Em=Psi.T@(De*Phi)-Psi.T@(NN[0][ie][:,None]*chi[0]); eE=dPsi*(fro(De*Phi)+dDPhi)+fro(Psi)*dDPhi+nuN*dPsi*(nchi[0]+dchi[0])+pp*dchi[0]+gam(2*ne)*(fro(Psi)*fro(De*Phi)+fro(NN[0][ie][:,None]*Psi)*fro(chi[0]))
    if o.lat: Em=np.diag([Em[0,0],(Psi.T@(De*Phi))[0,0]])                    # stripes: E(xi) = E_x xi_x^2 + E_y xi_y^2, N_y = 0
    eL,eT=Em[0,0],Em[1,1]; e=min(eL,eT)-eE; print('E(e_x) = [[%.6f %.1e],[%.1e %.6f]] error %.1e   (e_L, e_T)'%(Em[0,0],Em[0,1],Em[1,0],Em[1,1],eE),flush=True)
    PPhi=fro(PH(ext(Phi)))*pad+nP*dPhi; sup=0.;sx=0.;s1=0.
    for th in 2*np.pi*np.arange(24)/48:
        e1,e2=np.cos(th),np.sin(th); ch=e1*chi[0]+e2*chi[1]; Ee=np.array([[eL*e1*e1+eT*e2*e2]]) if o.lat else eT*np.eye(2)+(eL-eT)*np.outer((e1,e2),(e1,e2)); Ne=(e1*NN[0]+e2*NN[1])[ie][:,None]
        sup=max(sup,fro(PH(ext(Ne*ch-De*Phi+Phi@Ee)))); sx=max(sx,fro(PH(ext(ch)))); s1=max(s1,fro(PH(ext(De*ch-ch@Ee))))
    bern=1/np.cos(3*np.pi/48)*pad; dc=np.hypot(*dchi); ne_=np.hypot(eL,eT)+eE
    G0=sup*bern+nP*(nuN*dc+dDPhi+dPhi*ne_+(fro(Phi)+dPhi)*eE*1.5); Pchi=sx*bern+nP*dc; G1=s1*bern+nP*(nuD*dc+dc*ne_+(np.hypot(*nchi)+dc)*eE*1.5)
    from scipy.linalg import eigvalsh
    n1=0.; I=np.eye(len(f['lq'])); er=gam(4)*(fro(f['lin'][0])+fro(f['lin'][1]))                                   # sup over directions: 12 of 24 equidistant ones, Bernstein factor for degree 1
    for th in np.pi*np.arange(12)/12:
        l=np.cos(th)*f['lin'][0]+np.sin(th)*f['lin'][1]; w=eigvalsh(l); v_=max(abs(w[0]),abs(w[-1]))*1.0005+1e-9; assert posdef(v_*I+l,er) and posdef(v_*I-l,er); n1=max(n1,v_)
    n1=n1/np.cos(np.pi/24)*pad
    n1=max(n1,1.0); w=eigvalsh(f['lq'])[0]; n2=max(0.,-w)*1.001+1e-9; assert posdef(f['lq']+n2*np.eye(len(f['lq'])),gam(2)*fro(f['lq']))
    fk=kap*(fro(PH(ext(PhN)))*pad)*(fro(PsN-Psi)+dPe)
    print('constants p %.3f p0 %.3f |P Phi| %.3f |P chi| %.3f G0 %.3f G1 %.3f n1 %.3f n2 %.3f fk %.2e  dPsi %.1e dchi %.1e'%(pp,p0,PPhi,Pchi,G0,G1,n1,n2,fk,dPsi,dc),flush=True)
    # stripes: N_y = 0, so p(e) = p |cos th| and E(e) = e_x cos^2 + e_y sin^2; the weight mu may depend on the direction of xi (finitely many sectors)
    if o.lat: secs=[(pp*np.cos(j*np.pi/48),min(eL,eT)*0+eT*np.sin(j*np.pi/48)**2+eL*np.cos((j+1)*np.pi/48)**2-eE) for j in range(24)]
    else: secs=[(pp,e)]
    # parity (P, L_0 commute with G -> -G; Psi, G0-part odd; N_xi Psi, chi, G1-part even): even and odd parts of W have separate cross terms with alpha
    def cond(x,mu,pe,ee): me=m-fk-x*n1-x*x*n2-x*(pe*pad+x*p0)*(PPhi+x*Pchi); return ee>0 and me>0 and ((pe*pad+mu*x*x*G1)**2+(x*p0+mu*x*G0)**2)*(1+1e-9)<4*ee*mu*me
    mus=np.geomspace(1e-5,1e5,300); lim=[max(((x,mu) for x in np.geomspace(1e-3,.3,200) for mu in mus if cond(x,mu,*sc)),default=(0,0)) for sc in secs]; print('largest admissible xi0 per sector: smallest %.5f with mu %.3f, largest %.5f'%(*min(lim),max(lim)[0]))
    ok=e>0 and all(any(cond(xi0*(1+1e-9),mu,*sc) for mu in mus) for sc in secs)
    print('RESULT near0 %s xi0 %g e_L %.6f e_T %.6f +- %.1e time %.0f rss MB %.0f'%('PASS' if ok else 'FAIL',xi0,eL,eT,eE,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
if __name__=="__main__": main()
