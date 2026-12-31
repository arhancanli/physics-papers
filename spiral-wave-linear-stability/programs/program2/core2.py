"""SECOND PROGRAM for the core part (written from the statement in NOTES, not from box.py; other gauge, other elements, other order of elimination).
Statement for one disc |lam-(l0+i om n)|<=t: with Pi = projection on test functions (angular modes n+j, |j|<=M; per cell polynomials of degree <nt in r times exp(i j phi(r)); disc r<1: Zernike), for all trial x
  ka2 |Pi1 P(l0)x|^2 + sum tau_c |Pi2 P(l0)x|^2 - (1+e1)|(1-Pi)P(l0)x|^2 - (1+1/e1)[(1+e2)t^2|P'(l0)x|^2+(1+1/e2)rem^2|x|^2] > 0,   Pi1: r<R1, Pi2: R1<r<R2, zero data at R2, constant test function of the last cell left out.
Gauge: psi=theta+phi(r), phi'=k x/sqrt(x^2+s0^2)+be x/(x^2+4), x=r-1 (smooth), radial derivative d_r+i j phi'; cells of length 2/3 (1/2 for r<2; for n>=48 half of that below r=4.7: solutions like r^m), trial: cubic Hermite functions and (1-x^2)^2 times Jacobi polynomials; w=sqrt(r) y.
Elimination from R2 INWARDS: S_c <= min over bubbles and outer data of (T_c+S_{c+1}); at the end T_disc+E^T S_0 E>0. Potentials: directly from the solution file at Gauss nodes (sum of two or more pieces per cell).
31 Dec 2026, final version: 24 Gauss nodes on EVERY piece (before: 16) and max|m|+113 nodes on the disk: a-priori bound of the quadrature error for every cell (quadbound.py, claim 5.5), part of the 2e-5; run() refuses another omega, a hole in the list of cells, a start of the core outside the region of the energy part (bind()).
usage: core2.py SOL n l0 M t[,t..] [ka2]   |   core2.py SOL cover N0 N1 STEP OUTDIR   |   core2.py SOL large N0 N1 STEP OUTDIR   |   core2.py SOL near BORDERS n O|S part parts OUTDIR   |   core2.py SOL control"""
import sys, os, time, hashlib, numpy as np
from numpy.polynomial import legendre as Lg
from scipy.special import eval_jacobi
OMC=1.3660379085573; AA,BB,EPS,ETA=.8,.05,.03,.8; GAUGE=.3              # GAUGE=1: angle in which the far field is constant, 0: laboratory angle
def bub(x,n):                                              # (1-x^2)^2 J, first and second derivatives, J=Jacobi (4,4) polynomials (then w'' of different n are nearly orthogonal), scaled to |w''|_2 about 1
    o=np.zeros((3,len(x),n)); g,g1,g2=(1-x*x)**2,-4*x*(1-x*x),12*x*x-4
    for i in range(n):
        J=eval_jacobi(i,4,4,x); J1=(i+9)/2*eval_jacobi(i-1,5,5,x) if i else 0*x; J2=(i+9)*(i+10)/4*eval_jacobi(i-2,6,6,x) if i>1 else 0*x; s=1/(1.+i)**2; o[0,:,i],o[1,:,i],o[2,:,i]=s*g*J,s*(g1*J+g*J1),s*(g2*J+2*g1*J1+g*J2)
    return o
def herm(x,h):                                             # value and slope at -1, value and slope at 1 (slopes in the variable r, half length h)
    p=np.polynomial.polynomial; C=[(.5,-.75,0,.25),(.25*h,-.25*h,-.25*h,.25*h),(.5,.75,0,-.25),(-.25*h,-.25*h,.25*h,.25*h)]; return np.array([np.array([p.polyval(x,p.polyder(c,d) if d else c) for c in C]).T for d in range(3)])
def zer(m,i,r):                                            # r^|m| P_i^(0,|m|)(2r^2-1), normalized in r dr, and its Laplacian
    m=abs(m); y=2*r*r-1; N=np.sqrt(2*(m+2*i+1.)); p=eval_jacobi(i,0,m,y); p1=(i+m+1)*eval_jacobi(i-1,1,m+1,y) if i else 0*y; p2=(i+m+1)*(i+m+2)*eval_jacobi(i-2,2,m+2,y) if i>1 else 0*y; q=r**m; return N*q*p,N*q*(4*r*r*p2+4*(m+1)*p1)
class Background:
    """f_u and f_v of the approximate spiral, Fourier coefficients in psi, at given radii"""
    def __init__(s,fn):
        z=np.load(fn); s.z={k:z[k] for k in z.files}; s.sha=hashlib.sha256(open(fn,'rb').read()).hexdigest(); s.om=float(np.asarray(z["omega"],float)); s.nod=s.z["nodes"]; s.m=s.z["m"]; s.nt=1024; a=s.z["ag"]; h=np.diff(s.nod); s.ph=np.r_[0,np.cumsum(h*(a[1:]+a[:-1])/2)]; s.k,s.be,s.s0=GAUGE*.46423744692,GAUGE*.18590475,1.5
        s.B=[]; nb=s.z["b"].shape[1]
        for n in range(2,2+nb): s.B.append(Lg.legint(np.r_[np.zeros(n),np.sqrt((2*n+1)/2)],2,lbnd=-1))
    def phi(s,r): x=r-1; return s.k*(np.sqrt(x*x+s.s0**2)-s.s0)+s.be*.5*np.log(1+x*x/4)
    def dphi(s,r): x=r-1; q=np.sqrt(x*x+s.s0**2); return s.k*x/q+s.be*x/(x*x+4),s.k*s.s0**2/q**3+s.be*(4-x*x)/(x*x+4)**2
    def coef(s,r):                                         # coefficients of u in the angle theta+phi_sol(r), and phi_sol
        if r<1: return sum(s.z["d"][:,i]*np.array([zer(mm,i,np.array([r]))[0][0] if i<nj else 0. for mm,nj in zip(s.m,s.z["nj"])]) for i in range(s.z["d"].shape[1])),0.
        c=min(np.searchsorted(s.nod,r,side="right")-1,len(s.nod)-2); h=(s.nod[c+1]-s.nod[c])/2; x=np.array([(r-s.nod[c])/h-1]); H=herm(x,h)[0][0]; Y,b=s.z["y"],s.z["b"]; u=H[0]*Y[c,0]+H[1]*Y[c,1]+H[2]*Y[c+1,0]+H[3]*Y[c+1,1]+sum(Lg.legval(x[0],B)*b[c,i] for i,B in enumerate(s.B)); a=s.z["ag"]; e=r-s.nod[c]; return u,s.ph[c]+e*a[c]+e*e/(4*h)*(a[c+1]-a[c])
    def pots(s,r,LP):
        u,ps=s.coef(r); f=np.zeros((2,s.nt),complex); f[0][s.m%s.nt]=u; f[1][s.m%s.nt]=u/(1-1j*s.om*s.m); U,V=(np.fft.ifft(f,axis=1)*s.nt).real; W=U-(V+BB)/AA; p,q=((1-2*U)*W+U*(1-U))/EPS,-U*(1-U)/(AA*EPS); l=np.arange(-LP,LP+1); sh=np.exp(1j*l*(ps-(s.phi(r) if r>=1 else 0.))); P,Q=np.fft.fft(p)/s.nt,np.fft.fft(q)/s.nt; return P[l%s.nt]*sh,Q[l%s.nt]*sh
    def profile(s):                                        # sup over sample radii of |U_rr+U_r/r+U_tt/r^2+om U_t+f(U,V)|, V=(1-om d_t)^{-1}U: differences of fourth order inside the cells of the solution file
        o=0.; t=lambda c: np.fft.ifft(np.bincount(s.m%s.nt,c.real,s.nt)+1j*np.bincount(s.m%s.nt,c.imag,s.nt)).real*s.nt
        for r in np.r_[.35,.8,(s.nod[:-1]+s.nod[1:])[::4]/2]:
            h=.02; c=[(lambda u,p: u*np.exp(1j*s.m*p))(*s.coef(r+q*h)) for q in (-2,-1,0,1,2)]; d2=(-c[0]+16*c[1]-30*c[2]+16*c[3]-c[4])/(12*h*h); d1=(c[0]-8*c[1]+8*c[3]-c[4])/(12*h); U,V=t(c[2]),t(c[2]/(1-1j*s.om*s.m)); o=max(o,np.abs(t(d2+d1/r+(1j*s.om*s.m-s.m**2/r**2)*c[2])+U*(1-U)*(U-(V+BB)/AA)/EPS).max())
        return o
class Core2:
    def __init__(s,bg,M=32,LP=54,R1=36.,ncell=61,h0=2/3,nb=10,nj=13,ng=24,fine=False):
        s.bg,s.M,s.LP,s.R1,s.R2,s.nb,s.nj=bg,M,LP,R1,2+ncell*h0,nb,nj; s.j=np.arange(-M,M+1); s.L=2*M+1; s.cells=([(1.,1.5),(1.5,2.)] if not fine else [(1+q/4,1+(q+1)/4) for q in range(4)])+([(2+a*h0,2+(a+1)*h0) for a in range(ncell)] if not fine else [(2+q*h0/2,2+(q+1)*h0/2) for q in range(8)]+[(2+a*h0,2+(a+1)*h0) for a in range(4,ncell)]); s.nt=nb+2; o=np.arange(-M-LP,M+LP+1); ix=o[:,None]-s.j[None]+LP; s.ix=np.where((ix<0)|(ix>2*LP),2*LP+1,ix); s.lo=slice(LP,LP+s.L); s.C=[]; s.border=None; s.swt=0.; s.c0=-1; s.bound=False; s.ng=ng
        for a,b in s.cells:
            cut=np.r_[a,[z for z in bg.nod if a+1e-9<z<b-1e-9],b]; x,w=Lg.leggauss(ng); r=np.concatenate([(p+q)/2+(q-p)/2*x for p,q in zip(cut,cut[1:])]); wr=np.concatenate([(q-p)/2*w for p,q in zip(cut,cut[1:])]); h=(b-a)/2; X=(r-a)/h-1; H=herm(X,h); B=bub(X,nb); T=[np.c_[H[d][:,:2],B[d]*h*h,H[d][:,2:]]/h**d for d in range(3)]      # order: left data, bubbles, right data
            tst=np.array([Lg.legval(X,np.r_[np.zeros(n),np.sqrt((2*n+1)/2/h)]) for n in range(s.nt)]).T; P=np.array([bg.pots(z,LP) for z in r]); s.C.append((r,wr,T,tst,P[:,0],P[:,1]))
        s.nd=0
    def setn(s,n,disc=True):
        s.n=n; s.mm=s.j+n
        if not disc: return
        nd=int(np.abs(s.mm).max())+113                      # exact: degree at most 2(|m|+24+88)+1<=2 nd-1 (u: Zernike degree <=44, so f_u, f_v: <=88)
        if nd!=s.nd: s.nd=nd; x,w=Lg.leggauss(nd); r=(x+1)/2; s.rd,s.wd=r,w/2*r; P=np.array([s.bg.pots(z,s.LP) for z in r]); s.pd,s.qd=P[:,0],P[:,1]
        s.Z=np.array([[zer(m,i,s.rd) for i in range(s.nj)] for m in s.mm]); s.E=np.zeros((2*s.L,s.L*s.nj))
        for a,m in enumerate(s.mm):
            for i in range(s.nj): N=np.sqrt(2*(abs(m)+2*i+1.)); v=N; d=N*(abs(m)+2*i*(i+abs(m)+1)); s.E[a,a*s.nj+i]=v; s.E[s.L+a,a*s.nj+i]=d+v/2      # value and derivative at r=1: P_i(1)=1, P_i'(1)=i(i+m+1)/2, s'=4r
    def bind(s):
        """what the certificate is about: omega, the profile equation of the stored spiral at this omega, the list of cells without hole or overlap, the start of the core. Any change is refused"""
        om=s.bg.om; e=[]; C=s.cells
        if om!=OMC or float(s.bg.z["omega"])!=OMC: e.append("omega=%.13f is not %.13f"%(om,OMC))
        res=s.bg.profile()
        if res>1e-5: e.append("the stored spiral does not solve the profile equation at this omega (residual %.1e)"%res)
        if s.c0<0 and (C[0][0]!=1. or s.nd<=0): e.append("the disk or the first cell is missing")
        for (a,b),(c,d) in zip(C,C[1:]):
            if abs(b-c)>1e-12: e.append("hole or overlap at r=%.4f..%.4f"%(b,c))
        if abs(C[-1][1]-s.R2)>1e-12 or min(abs(a-s.R1) for a,_ in C)>1e-12: e.append("wrong end of the core")
        if len(s.C)!=len(C) or any(abs(z[1].sum()-(b-a))>1e-12 or z[0][0]<a or z[0][-1]>b for z,(a,b) in zip(s.C,C)): e.append("the quadrature nodes do not belong to the cells")
        if s.c0>=0 and C[s.c0][1]>s.n/4.9-5.3: e.append("the core starts outside the region of the energy part")
        if e: raise SystemExit("REFUSED: "+"; ".join(e))
        s.bound=True; ends=" ".join("%.6f"%a for a,_ in C)+" %.6f"%C[-1][1]; return "BIND spiral %s omega %.13f residual %.1e cells %d of [1,%.6f] list %s nodes %d a piece, disk %d"%(s.bg.sha[:16],om,res,len(C),C[-1][1],hashlib.sha256(ends.encode()).hexdigest()[:16],s.ng,s.nd)
    def mats(s,P,Q,l0):
        z=np.zeros((len(P),1)); K=1/(1+l0-1j*s.bg.om*s.j); F=np.c_[P,z][:,s.ix]; G=np.c_[Q,z][:,s.ix]; return F+G*K,G*K**2
    def cell(s,c,l0):
        r,w,T,tst,P,Q=s.C[c]; L,om,j=s.L,s.bg.om,s.j; A,B=s.mats(P,Q,l0); k=np.arange(L); a1,a2=s.bg.dphi(r); r1=ETA*np.minimum(1,r-1); r2=ETA*(r<2); A[:,s.lo.start+k,k]+=(.25-s.mm**2)/r[:,None]**2+(r1[:,None]+1j*j*a1[:,None])**2+r2[:,None]+1j*j*a2[:,None]+1j*om*j-l0; B[:,s.lo.start+k,k]+=1; nq,nf=len(r),T[0].shape[1]; D=nf*L
        c1=2*(r1[:,None]+1j*j*a1[:,None]); C=T[2][:,:,None]+T[1][:,:,None]*c1[:,None,:]                    # nodes x functions x j : diagonal part
        W=np.einsum("i,ib,id->bdi",w,T[0],T[0]).reshape(nf*nf,nq); f=lambda X: (W@X.reshape(nq,-1)).reshape(nf,nf,L,L).transpose(0,2,1,3).reshape(D,D); G=f(np.conj(np.swapaxes(A,1,2))@A)
        X=np.zeros((nf,L,nf,L),complex); Alo=A[:,s.lo]
        for o in range(L): X[:,:,:,o]=((T[0]*w[:,None]).T[:,None,:]*np.conj(Alo[:,o]).T[None]).reshape(nf*L,nq).dot(C[:,:,o]).reshape(nf,L,nf)
        X=X.reshape(D,D); G=G+X+X.conj().T; G=G.reshape(nf,L,nf,L); G[:,k,:,k]+=np.einsum("i,ibk,idk->kbd",w,C.conj(),C); G=G.reshape(D,D)
        H=np.einsum("in,ib,ioa->noba",tst*w[:,None],T[0],Alo,optimize=True); H[:,k,:,k]+=np.einsum("in,ibk->knb",tst*w[:,None],C); H=H.reshape(s.nt*L,D); T1=f(np.conj(np.swapaxes(B,1,2))@B); Gz=np.kron((T[0]*w[:,None]).T@T[0],np.eye(L)); return G,H,T1,Gz
    def disc(s,l0):
        w=s.wd; L,nj=s.L,s.nj; A,B=s.mats(s.pd,s.qd,l0); k=np.arange(L); A[:,s.lo.start+k,k]+=1j*s.bg.om*s.j-l0; B[:,s.lo.start+k,k]+=1; R,Rl=s.Z[:,:,0],s.Z[:,:,1]; nq=len(w); D=L*nj; G=np.zeros((D,D),complex); T1=np.zeros((D,D),complex); H=np.zeros((L,nj-1,D),complex)
        for i in range(0,nq,8):                            # a few radii at a time (memory)
            q=slice(i,i+8); V=np.einsum("ioa,ani->ioan",A[q],R[:,:,q]); V[:,s.lo.start+k,k]+=Rl[:,:,q].transpose(2,0,1); m_=len(V); H+=np.einsum("i,oni,iob->onb",w[q],R[:,:nj-1,q],V[:,s.lo].reshape(m_,L,D),optimize=True); V=V.reshape(-1,D)*np.repeat(np.sqrt(w[q]),A.shape[1])[:,None]; G+=V.conj().T@V
            V=np.einsum("ioa,ani->ioan",B[q],R[:,:,q]).reshape(-1,D)*np.repeat(np.sqrt(w[q]),A.shape[1])[:,None]; T1+=V.conj().T@V
        H=H.reshape(L*(nj-1),D)
        Gz=np.zeros((L,nj,L,nj)); Gz[k,:,k]+=np.einsum("i,ani,abi->anb",w,R,R); Gz=Gz.reshape(D,D)
        if s.border is not None:                           # unknowns (x,s), operator (P y-sum s_i g_i, wphi<phi_i,y>), g_i and phi_i in the span of the first 12 Zernike functions of every mode, orthonormal; swt: the form also contains -swt^2|s|^2
            g,ph,wp=s.border; p=len(g); q=np.zeros((len(H),p),complex); q[:]=g.reshape(p,-1).T; f=np.zeros((p,L,nj),complex); f[:,:,:12]=ph; f=wp*f.reshape(p,-1).conj()
            Hb=np.block([[H,-q],[f,np.zeros((p,p))]]); X=H.conj().T@q; Gb=np.block([[G+f.conj().T@f,-X],[-X.conj().T,np.eye(p)]]); z=lambda Y: np.block([[Y,np.zeros((D,p))],[np.zeros((p,D+p))]]); return Gb,Hb,z(T1),z(Gz)
        return G,H,T1,Gz
    def dropped(s,H):                                      # d_a: orthogonal to the images of the bubbles, least effort for the outer data
        L=s.L; X=H.reshape(s.nt,L,s.nb+4,L); R=np.zeros((L,H.shape[1]),complex)
        for a in range(L):
            B=X[:,a,2:2+s.nb,a]; C=X[:,a,2+s.nb:,a]; P=np.eye(s.nt)-B@np.linalg.pinv(B); u,z,_=np.linalg.svd(P@C); R[a]=np.tensordot(u[:,1].conj(),X[:,a],(0,0)).reshape(-1)
        return R.conj().T@R
    def run(s,l0,ts,ka2=.6,e1=3.,extra=2e-5,tmax=300.):
        """True/False for every radius in ts"""
        if not s.bound: print(s.bind(),flush=True)
        ts=np.array(ts,float); seen=0.; k0=np.abs(1/(1+l0-1j*s.bg.om*np.arange(-300,301))).max(); ok=np.ones(len(ts),bool); S=[None]*len(ts); why=[None]*len(ts); L=s.L
        rem=ts**2*10.9*k0**3/np.maximum(1-ts*k0,.05)+extra; e2=np.clip(1.1*rem/np.maximum(ts,1e-9)/11.,.03,3.)
        rnd=lambda big,d: 4e-14*(big/d**2).sum()+10*(len(d)+3)*len(d)*2.**-53                # entries: relative errors of sums of at most 300 products against the sizes that cancel (Cauchy-Schwarz: norm at most the trace); Cholesky: standard bound
        e1_=e1
        for c in range(len(s.cells)-1,s.c0-1,-1):
            e1=.15 if s.c0>=0 and c<=s.c0+2 else e1_                                                 # the split of the square may differ from cell to cell
            seen+=s.cells[c][1]-s.cells[c][0] if c>=0 else 1.; G,H,T1,Gz=s.cell(c,l0) if c>=0 else s.disc(l0); last=c==len(s.cells)-1; nf=G.shape[0]//L
            if last: D=(nf-2)*L; G,T1,Gz,H=G[:D,:D],T1[:D,:D],Gz[:D,:D],H[L:,:D]
            HH=H.conj().T@H
            if c>=0 and c==s.c0: HH=HH-s.dropped(H)                                                  # start without disc: zero data at the inner end, one test function a mode is given up (its sources belong to the energy part)
            k2=ka2 if c<0 or s.cells[c][0]<s.R1-1e-9 else min(tmax,ka2*12.**(s.cells[c][0]-s.R1+2/3))
            for q in np.flatnonzero(ok):
                F=(k2+1+e1)*HH-(1+e1)*G-(1+1/e1)*((1+e2[q])*ts[q]**2*T1+(1+1/e2[q])*rem[q]**2*Gz); F=(F+F.conj().T)/2; big=(k2+2*(1+e1))*np.abs(np.diag(G)).real                # size of the terms that cancel: for the rounding shift
                try:
                    if c>=0:
                        n2=2*L; 
                        if not last: F[-n2:,-n2:]+=S[q]
                        if c==s.c0: F=F[n2:,n2:]; d=np.sqrt(np.maximum(np.diag(F).real,1e-300)); np.linalg.cholesky(F/d[:,None]/d[None]-rnd(big[n2:],d)*np.eye(len(d))); continue
                        d=np.sqrt(np.maximum(np.diag(F).real,1e-300)); err=rnd(big,d)
                        if err>.2: raise np.linalg.LinAlgError
                        B=F/d[:,None]/d[None]; Ch=np.linalg.cholesky(B[n2:,n2:]-err*np.eye(len(d)-n2)); Y=np.linalg.solve(Ch,B[n2:,:n2]); Sn=B[:n2,:n2]-Y.conj().T@Y; Sn=(Sn+Sn.conj().T)/2-(60*err+1e-10)*np.eye(n2)      # S is only a proposal ..
                        B[:n2,:n2]-=Sn; B[np.arange(len(d)),np.arange(len(d))]-=err; np.linalg.cholesky(B); S[q]=Sn*d[:n2,None]*d[None,:n2]                                       # .. T_c+S_{c+1}-S_c>0 is what is proved
                    else:
                        E_=s.E if s.border is None else np.c_[s.E,np.zeros((2*L,len(s.border[0])))]; A=E_.T@S[q]@E_; F=F+(A+A.conj().T)/2
                        if s.border is not None: b_=np.arange(L*s.nj,len(F)); F[b_,b_]-=s.swt**2
                        d=np.sqrt(np.maximum(np.diag(F).real,1e-300)); err=rnd(big+(np.abs(E_).T@np.sqrt(np.abs(np.diag(S[q]))))**2,d)
                        if err>.2: raise np.linalg.LinAlgError
                        np.linalg.cholesky(F/d[:,None]/d[None]-err*np.eye(len(d)))
                except np.linalg.LinAlgError: ok[q]=False; why[q]=s.cells[c][0] if c>=0 else 0.
            if not ok.any(): break
        else: assert abs(seen-(s.R2 if s.c0<0 else s.R2-s.cells[s.c0][0]))<1e-9,"cells left out"
        return ok,why
def cover(co,out,x0,x1,y0,y1,first,ka2=.6,grow=2.2,least=.012):
    """rectangle [x0,x1]x[y0,y1] of lam0: columns of tiles, a tile passes when the disc through its corners passes; otherwise it is quartered"""
    x=x0; done=bad=0; tm=9.; area=0.; f=first
    while x<x1-1e-12:
        t=f*(1+grow*(x+.1)); k=max(1,int(np.ceil((y1-y0)/(1.42*t)))); h=(y1-y0)/k; w=min(2*np.sqrt(max(t*t-h*h/4,1e-8)),x1-x); todo=[(x,y0+i*h,w,h) for i in range(k)]; b0=bad
        while todo:
            a,b,p,q=todo.pop(); r=.5*np.hypot(p,q)*(1+1e-9); ok,why=co.run(complex(a+p/2,b+q/2),[r],ka2=ka2); print("%s n=%d %.6f %.6f %.6f %.6f t=%.5f %s"%("TILE" if ok[0] else "QUARTER",co.n,a,b,p,q,r,why[0]),file=out,flush=True)
            if ok[0]: done+=1; area+=p*q; tm=min(tm,r)
            else:
                bad+=1
                if r<least: return False,done,bad,tm
                todo+=[(a+u*p/2,b+v*q/2,p/2,q/2) for u in (0,1) for v in (0,1)]
        f*=1.1 if bad==b0 else .87; x+=w
    return abs(area-(x1-x0)*(y1-y0))<1e-7*(x1-x0),done,bad,tm
if __name__=="__main__":
    t0=time.time(); bg=Background(sys.argv[1]); om=bg.om
    if sys.argv[2]=="cover":                               # complete strip [-.1,12]x[-om/2,om/2] for n=N0,N0+STEP,..<=N1
        N0,N1,ST=map(int,sys.argv[3:6]); os.makedirs(sys.argv[6],exist_ok=True); good=tot=0
        for n in range(N0,N1+1,ST):
            t1=time.time(); tot+=1; co=Core2(bg,fine=n>=48); co.setn(n)
            with open("%s/second%03d.log"%(sys.argv[6],n),"w") as g: r=cover(co,g,-.1,12.,-om/2-1e-9,om/2+1e-9,min(.17,.082*(1+n/65.)))
            good+=r[0]; print("RESULT core2 n=%d: %d tiles, %d quartered, least radius %.4f, %.0f s: %s"%(n,r[1],r[2],r[3],time.time()-t1,"PASS" if r[0] else "FAIL"),flush=True)
        print("RESULT core2 part %d..%d step %d: %d of %d: %s"%(N0,N1,ST,good,tot,"PASS" if good==tot else "FAIL"))
    elif sys.argv[2]=="large":                             # 96<=n<=139: core2.py SOL large N0 N1 STEP OUTDIR ; the core starts at rin (sources below rin+.7 belong to the energy part)
        N0,N1,ST=map(int,sys.argv[3:6]); os.makedirs(sys.argv[6],exist_ok=True); co=Core2(bg); good=tot=0
        for n in range(N0,N1+1,ST):
            t1=time.time(); tot+=1; co.setn(n,False); co.bound=False; rin=max(2.,np.floor(2*(n/4.9-6))/2); co.c0=max(i for i,z in enumerate(co.cells) if z[0]<=rin+1e-9)
            with open("%s/large%03d.log"%(sys.argv[6],n),"w") as g: r=cover(co,g,-.1,12.,-om/2-1e-9,om/2+1e-9,.25,grow=1.)
            good+=r[0]; print("RESULT core2 large n=%d from r=%.2f: %d tiles, %d quartered, least radius %.4f, %.0f s: %s"%(n,co.cells[co.c0][0],r[1],r[2],r[3],time.time()-t1,"PASS" if r[0] else "FAIL"),flush=True)
        print("RESULT core2 part large %d..%d step %d: %d of %d: %s"%(N0,N1,ST,good,tot,"PASS" if good==tot else "FAIL"))
    elif sys.argv[2]=="near":                              # n=0,1: core2.py SOL near BORDERS n O|S part parts OUTDIR ; O: strip outside Omega without borders, S: Omega with borders, ka2=.4, |s|<=sqrt(.4)/.03 |source|
        f,n,kind,i0,k0=sys.argv[3],int(sys.argv[4]),sys.argv[5],int(sys.argv[6]),int(sys.argv[7]); os.makedirs(sys.argv[8],exist_ok=True); g=open("%s/near%d%s%d.log"%(sys.argv[8],n,kind,i0),"w"); co=Core2(bg); co.setn(n); h=om/2+1e-9; Y0,Y1=(0.,.3) if n==0 else (-.35,.3); t1=time.time()
        if kind=="S":
            z=np.load(f); co.swt=.03; o=[]
            for a in ("phi_","g_"): A=np.array([z[a+b].ravel() for b in (["a0"] if n==0 else ["a1","a2"])]).T; q,_=np.linalg.qr(A); o.append(q.T.reshape(A.shape[1],-1,12))
            co.border=(o[1],o[0],8.); d=(Y1-Y0)/k0; r=[cover(co,g,-.1,.25,Y0+i0*d,Y0+(i0+1)*d,.03,ka2=.4,grow=0.,least=.006)]
        else: r=[cover(co,g,*q[:4],q[4]) for i,q in enumerate([(.25,12.,(0. if n==0 else -h),h,.035),(-.1,.25,Y1,h,.045)]+([(-.1,.25,-h,Y0,.045)] if n else [])) if i%k0==i0]
        print("RESULT core2 near n=%d %s part %d/%d: %d tiles, %d quartered, least radius %.4f, %.0f s: %s"%(n,kind,i0,k0,sum(q[1] for q in r),sum(q[2] for q in r),min(q[3] for q in r),time.time()-t1,"PASS" if all(q[0] for q in r) else "FAIL"))
    elif sys.argv[2]=="rect":                              # one rectangle x0<=Re lam0<=x1, y0<=Im lam0<=y1 for one n (pieces of the strip outside Omega, or of Omega itself): core2.py SOL rect n x0 x1 y0 y1 FIRST OUTFILE [BORDERS KA2 SWT]; with BORDERS: ka2=KA2 and |s|<=sqrt(KA2)/SWT |source|
        n=int(sys.argv[3]); x0,x1,y0,y1,first=map(float,sys.argv[4:9]); g=open(sys.argv[9],"w"); co=Core2(bg); co.setn(n); t1=time.time(); ka2=.6; sw=0.; tag="no borders"
        if len(sys.argv)>10:
            z=np.load(sys.argv[10]); ka2,sw=map(float,sys.argv[11:13]); co.swt=sw; o=[]
            for a in ("phi_","g_"): A=np.array([z[a+b].ravel() for b in (["a0"] if n==0 else ["a1","a2"])]).T; q,_=np.linalg.qr(A); o.append(q.T.reshape(A.shape[1],-1,12))
            co.border=(o[1],o[0],8.); tag="borders, |s|<=%.1f |source|"%(np.sqrt(ka2)/sw)
        r=cover(co,g,x0,x1,y0,y1,first,ka2=ka2,grow=2.2 if sw==0. else 0.,least=.004)
        print("RESULT core2 rect n=%d [%.7f,%.7f]x[%.7f,%.7f] ka2=%g %s: %d tiles, %d quartered, least radius %.4f, %.0f s: %s"%(n,x0,x1,y0,y1,ka2,tag,r[1],r[2],r[3],time.time()-t1,"PASS" if r[0] else "FAIL"))
    elif sys.argv[2]=="control":                           # must fail: a disc around the eigenvalue i om (n=1, lam0=0) without borders; f_v times .5 has other eigenvalues: no control; ka2=.05: too small
        co=Core2(bg); co.setn(1); a=co.run(0j,[.02])[0][0]; co.setn(6); b=co.run(1.+0j,[.1],ka2=.05)[0][0]; c=co.run(1.+0j,[.1])[0][0]; print("eigenvalue inside:",a,"; ka2=.05:",b,"; true case:",c); print("RESULT core2 control: %s"%("PASS" if not a and not b and c else "FAIL"))
    elif sys.argv[2]=="damaged":                           # must be REFUSED: another omega; another omega with the literal check switched off (the profile equation finds it); a cell left out; the core of n=96 started too far out; and the true case must run
        def tryit(f):
            co=Core2(bg); co.setn(6)
            try: f(co); return "RAN: %s"%co.run(1.+0j,[.1])[0][0]
            except SystemExit as x: return str(x)
            finally: globals().update(OMC=1.3660379085573); bg.om=OMC
        def om1(co): bg.om=OMC+1e-3
        def om2(co): bg.om=OMC+1e-3; globals().update(OMC=bg.om); bg.z["omega"]=bg.om
        def hole(co): del co.cells[20],co.C[20]
        def first(co): del co.cells[0],co.C[0]
        def far(co): co.setn(96,False); co.c0=25
        r=[]
        for name,f in (("omega+1e-3",om1),("omega+1e-3 also in the file and in the literal",om2),("cell at r=14 left out",hole),("first cell left out",first),("n=96, core from r=%.1f"%Core2(bg).cells[25][0],far)): z=float(bg.z["omega"]); r.append(tryit(f)); bg.z["omega"]=z; print("damaged:",name,"->",r[-1],flush=True)
        t=tryit(lambda co: None); print("true case ->",t); print("RESULT core2 damaged: %s"%("PASS" if all(x.startswith("REFUSED") for x in r) and t=="RAN: True" else "FAIL"))
    else:
        n=int(sys.argv[2]); l0=complex(sys.argv[3]); M=int(sys.argv[4]); ts=[float(z) for z in sys.argv[5].split(",")]; ka2=float(sys.argv[6]) if len(sys.argv)>6 else .6
        co=Core2(bg,M,fine=n>=48); t1=time.time(); co.setn(n); r=co.run(l0,ts,ka2=ka2); print("n",n,"l0",l0,"M",M,"t",ts,r,"setup %.1f s run %.1f s"%(t1-t0,time.time()-t1))
