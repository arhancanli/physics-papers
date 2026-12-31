"""Certificate: Bloch spectrum of the wave train of the Barkley model in the plane (D_v=0), all wave numbers gamma (along) and l (across), zeta=l^2.
L(g,z)(u,v) = ((k d+i g)^2 u - z u + om d u + fu u + fv v, om d v + u - v) on L2(circle;C^2).
Lyapunov form with inertia: S=X*DX (D=diag, p negative entries) on |m|<=M0, S=1 on |m|>M0; if F(w)=-2 Re<S(L+th)w,w> >0 for w=Vy then L has at most p eigenvalues (with multiplicity) in Re>=-th.
Double precision; rounding and all enclosures enter through one shift (function shift). usage: wt_cert.py train.npz [bad]   (bad: control with fv*1.9: must FAIL)"""
import sys, time, numpy as np
t0=time.time(); d=np.load(sys.argv[1]); ctl=len(sys.argv)>2; q=d["q"]; n=(len(q)-1)//2; k=float(d["k"]); om=float(d["om"]); A_,B_,E_=.8,.05,.03
m=np.arange(-n,n+1); v=q/(1-1j*om*m); one=np.zeros(4*n+1); one[2*n]=1; pad=lambda x,w: np.pad(x,(w-(len(x)-1)//2,)*2)
w=q-v/A_; w[n]-=B_/A_; t=pad(q,2*n)-np.convolve(q,q); s1=-2*q; s1[n]+=1; fu=(np.convolve(s1,w)+t)/E_; fv=-t/(A_*E_)*(1.9 if ctl else 1); c0=2*n
# enclosure errors: |dq|_1<=rad, |K|<=1, |dK/dom| bounded by |m|/(1+om^2m^2)<=1/(2 om) ; everything in l1
q1=np.abs(q).sum(); rad=float(d["rad"])*2+float(d["omr"])/om*q1; w1=np.abs(w).sum(); dw=rad*(1+1/A_); du=(2*rad*w1+(1+2*q1)*dw+(1+2*q1)*rad+dw*2*rad)/E_*1.01+1e-11; dv=(1+2*q1)*rad/(A_*E_)*1.01+1e-11
M0,M1,M2=48,56,132; LP=M2-M1; lam=np.arange(-2*n,2*n+1); tail=np.abs(fu[np.abs(lam)>LP]).sum()+np.abs(fv[np.abs(lam)>LP]).sum()
th_=2*np.pi*np.arange(8192)/8192; vals=[]
for f in (fu,fv):
    F=np.fft.ifft(np.fft.ifftshift(np.pad(f,(8192-len(f))//2+1)[1:8193] if 0 else np.r_[f[c0:],np.zeros(8192-len(f)),f[:c0]]) if 0 else np.r_[f[c0:],np.zeros(8192-len(f)),f[:c0]])*8192
    mar=.5*(np.pi/8192)**2*(lam**2*np.abs(f)).sum()+1e-9; vals.append((F.real.min()-mar,F.real.max()+mar))
au=max(-vals[0][0],vals[0][1])+du; ap=vals[0][1]+du; b=max(-vals[1][0],vals[1][1])+dv
print("f_u in [%.3f,%.3f], f_v in [%.3f,%.3f]; enclosure errors %.1e %.1e, coefficients beyond %d: %.1e"%(*vals[0],*vals[1],du,dv,LP,tail))
mm=np.arange(-M2,M2+1); nn=len(mm); low=np.abs(mm)<=M0; mid=np.abs(mm)>M1; idx=mm[:,None]-mm[None]+c0; Tu,Tv=fu[idx],fv[idx]
io=np.r_[np.flatnonzero(low),nn+np.flatnonzero(low)]; no=len(io)
def Lm(g,z):
    A=np.zeros((2*nn,2*nn),complex); A[:nn,:nn]=Tu+np.diag(-(k*mm+g)**2-z+1j*om*mm); A[:nn,nn:]=Tv; A[nn:,:nn]=np.eye(nn); A[nn:,nn:]=np.diag(1j*om*mm-1); return A
du1=np.r_[-2*k*mm,np.zeros(nn)].astype(complex); I_u=np.r_[np.ones(nn),np.zeros(nn)]
# modes beyond M2 (g real |g|<=.24 or complex small): subtract from the finite form s.t. the remaining form in (u_h,v_h) is positive
def highsub(th):                                          # returns the numbers subtracted from |u_mid|^2,|v_mid|^2; checks the 2x2 form of the high modes
    K2=(k*(M2+1)-.25)**2-.07; al,be=K2-ap-th-10.,1.0*(1-th); r=2*(K2-ap-th)-al; s=2*(1-th)-be; assert r>0 and s>0 and r*s>(b+1)**2*1.02
    return ((2*au+0.)**2*2)/al+b*b/be, 2*b*b/al           # cross terms: (2au|u|+b|v|)^2/al <= 2(2au)^2/al|u|^2+2b^2/al|v|^2 ; 2b|v_h||u_mid|<=be|v_h|^2+b^2/be|u_mid|^2
def frame(g,z,w1=1.):
    lo=Lm(g,z)[np.ix_(io,io)]; ev,Vl=np.linalg.eig(lo); i=np.argsort(-ev.real); ev,Vl=ev[i],Vl[:,i]; Vl=Vl/np.linalg.norm(Vl,axis=0); V=np.eye(2*nn,dtype=complex); V[np.ix_(io,io)]=Vl; X=np.eye(2*nn,dtype=complex); X[np.ix_(io,io)]=np.linalg.inv(Vl)
    lab=np.ones(2*nn)*9; lab[io]=np.arange(no)/1e3; return ev,V,X,io[0]
def dlt(z): return (du+dv+2*tail+2.02*k*float(d["kr"])*M0**2+float(d["omr"])*M2)*1.001     # norm of the uncertain part of L (diagonal part of k for |m|>M0: see KAP)
KAP=4.1*float(d["kr"])*k*(mm*(np.abs(mm)>M0))**2                                                        # 2 d(k^2) m^2 on |m|>M0, subtracted from the form
def errform(V,X,D,z):                                     # |2 Re<D X dL V y,y>| <= dl (be |V y|^2+|X* D y|^2/be), subtracted from the form
    Y=(D[:,None]*X); be=np.linalg.norm(Y[io[0]])/np.linalg.norm(V[:,io[0]]); return dlt(z)*(be*(V.conj().T@V)+(Y@Y.conj().T)/be)*1.0001+np.diag(np.r_[KAP,0*KAP])
def shift(V,X,D,z): return 2*D.max()*np.linalg.norm(V,2)*np.linalg.norm(X,2)*1.5e4*2.**-53*((k*M2+.3)**2+z+om*M2+au+b+2)     # rounding only
U_=2.**-53
def pd(F,sh):                                             # F Hermitian up to an error of 2-norm sh: proves F>0
    s=1/np.sqrt(np.maximum(np.diag(F).real,1e-300)); G=F*s[:,None]*s[None]; e=sh*s.max()**2+8*(len(F)+3)*U_*len(F)*1.1
    if e>.5: return False
    try: np.linalg.cholesky(.5*(G+G.conj().T)-e*np.eye(len(F))); return True
    except np.linalg.LinAlgError: return False
def box(g0,dg,z0,dz,th,w1):
    ev,V,X,i1=frame(g0,z0); D=np.ones(2*nn); D[io[0]]=w1; hu,hv=highsub(th); sub=np.r_[np.where(mid,hu,0.),np.where(mid,hv,0.)]
    XV=X@V; P=lambda A: (lambda N: -(N+N.conj().T))(XV.conj().T@((D[:,None]*X)@(A@V)))
    F0=P(Lm(g0,z0)+th*np.eye(2*nn))-np.diag(sub)-errform(V,X,D,z0+dz); F1=P(np.diag(du1-2*g0*I_u)); F2=P(np.diag(-I_u+0j)); sh=shift(V,X,D,z0+dz)
    for a in (-dg,dg):
        for c in (0,dg*dg):
            for e in (-dz,dz):
                if not pd(F0+a*F1+(c+e)*F2,sh):
                    try: iC=np.linalg.inv(np.linalg.cholesky(F0)); SPL[0]=dg*np.linalg.norm(iC@F1@iC.conj().T)>dz*np.linalg.norm(iC@F2@iC.conj().T)
                    except np.linalg.LinAlgError: SPL[0]=(2*dg)/max(g0+dg,.02)>2*dz/(z0+dz)*.7
                    return False
    return True
SPL=[True]
def main():
    # 1. neighbourhood of (0,0): scalar equation for the slow eigenvalue on a complex polydisc
    ev,V,X,i1=frame(0.,0.); th2=.2; D=np.ones(2*nn); hu,hv=highsub(th2); j1=io[0]; rest=np.setdiff1d(np.arange(2*nn),[j1]); N0=X@Lm(0,0)@V; N1=X@(du1[:,None]*V); N2=X@(I_u[:,None]*V)
    err=shift(V,X,D,0.); dl=dlt(0.); A0=N0[np.ix_(rest,rest)]; sub=np.r_[np.where(mid,hu,0.),np.where(mid,hv,0.)]
    G=-(N0+N0.conj().T)-2*th2*np.eye(2*nn)-np.diag(sub)-errform(V,X,D,0.); G=G[np.ix_(rest,rest)]-err*np.eye(len(rest)); ok=pd(G,err); C=np.linalg.cholesky(.5*(G+G.conj().T)); iC=np.linalg.inv(C)   # 2 Re<D(-A-th2)y,y> >= |C* y|^2 =: |y|_G^2
    f=lambda x: np.linalg.norm(iC@x); ne=np.linalg.norm(iC,2); e11=abs(N0[j1,j1])+dl*np.linalg.norm(X[j1])*np.linalg.norm(V[:,j1])+err
    e12=f(N0[j1,rest].conj())+dl*np.linalg.norm(X[j1])*np.linalg.norm(V[:,rest]@iC.conj().T,2)+err*ne; e21=f(N0[rest,j1])+dl*np.linalg.norm(iC@X[rest],2)*np.linalg.norm(V[:,j1])+err*ne
    r1,r2=[2*np.linalg.norm(iC@N[np.ix_(rest,rest)]@iC.conj().T,2) for N in (N1,N2)]; r1=r1+2*2*k*(M2+1)/((k*(M2+1))**2-ap-th2-1)+.05; r2+=.01
    a1=N1[j1,j1]; a2=N2[j1,j1]; n12,n21,m12,m21=f(N1[j1,rest].conj()),f(N1[rest,j1]),f(N2[j1,rest].conj()),f(N2[rest,j1])
    y=np.linalg.solve(-A0,N1[rest,j1]); rs=f(A0@y+N1[rest,j1])+2*dl*np.linalg.norm(iC@X[rest],2)*np.linalg.norm(V[:,rest]@y)+(e11+err)*ne*ne*0
    c20=(-a2+N1[j1,rest]@y).real; c01=-a2.real; cg=abs(a1.imag); hl=4*ne**2*e12*e21
    ce=2*n12*rs+(4*(e12*n21+n12*e21+e12*e21*r1)*(r1+4*ne**2*(abs(a1)+1))+4*e12*e21*(r2+r1**2+8*ne**4*(abs(a1)+1)**2)+4*(e12*m21+m12*e21)+hl*10+4*dl*np.linalg.norm(X[j1])*np.linalg.norm(V[:,j1])*0+err)*2/(1-hl)     # derivatives of the scalar equation at 0, resolvent factors <=2 in the G norm
    print("at 0: eigenvalues",np.round(ev[:4],6),"; e11 %.1e e12 %.1e e21 %.1e shift %.1e dL %.1e; c_g=%.6f d_par=%.5f d_perp=%.5f (error <= %.1e)"%(e11,e12,e21,err,dl,cg,-c20,-c01,ce))
    best=None
    for g1 in np.geomspace(.2,1e-4,60):
        Z1=g1*.5; q_=1-g1*r1-(g1**2+Z1)*r2
        if q_<.3: continue
        ka=2/q_; x=e12+g1*n12+(g1*g1+Z1)*m12; yy=e21+g1*n21+(g1*g1+Z1)*m21; L1=e11+err+g1*abs(a1)+(g1**2+Z1)*abs(a2)+ka*x*yy
        if L1<th2*.999 and ka*ka*x*yy*ne**2<.9: best=(g1,Z1,L1); break                                   # all eigenvalues with Re>=-th2 are roots of lam=h(lam), |h|<=L1, contraction: exactly one, analytic in (gamma,zeta); lam-a1*gamma is bounded by L1-g1|a1|, Cauchy for its coefficients
    if best is None or not ok: print("neighbourhood",[(g1,1-g1*r1-(g1**2+g1*.5)*r2) for g1 in (.1,.03,.01,.003,.001)],"RESULT wave train: FAIL (neighbourhood)",r1,r2,n12,n21); return
    g1,Z1,L1=best; gN=g1*.5
    rem=lambda x,z: 1/((1-x*x)*(1-z))-1-x*x-z
    while gN>1e-6:                                           # remainder <= half of the main term on |g|<=gN, 0<=z<=gN^2*zr
        xs=np.linspace(1e-6,gN,60); zz=np.linspace(0,gN**2*4,60); Xg,Zg=np.meshgrid(xs,zz); R=(L1-g1*abs(a1))*rem(Xg/g1,Zg/Z1); M_=(-c20-ce)*Xg**2+(-c01-ce)*Zg
        if (R<=.45*M_).all(): break                       # both sides are sums of monomials of weight>=2: R/M_ is increasing along rays, checked on the grid, reserve .05
        gN*=.95
    print("neighbourhood: polydisc |g|<=%.4f |z|<=%.5f, |lam|<=%.3f, second part Re<=-%.1f; Re lam <= -(d_par g^2+d_perp z)/2 for |g|<=%.5f, z<=%.2e"%(g1,Z1,L1,th2,gN,4*gN**2))
    # 2. covering of the rest, p=0
    zN=4*gN**2; gm=k/2*1.0000001; ZM=24.; work=[(0.,gm,0.,.25),(0.,gm,.25,1.),(0.,gm,1.,3.),(0.,gm,3.,8.),(0.,gm,8.,ZM)]; cnt=0; cmin=9e9; tmin=9e9; bad=0; vol=0; small=(9,9); out=[]
    while work:
        g,h,z,y=work.pop()
        if h<=gN and y<=zN: vol+=(h-g)*(y-z); continue
        if cnt%100==0: print("  forms",cnt,"boxes",len(out),"left",len(work),"at",(g,h,z,y),round(time.time()-t0),"s",flush=True)
        gc,zc=(g+h)/2,(z+y)/2; lead=frame(gc,zc)[0][0].real; th=min(.5,-.5*lead); okb=False; cnt+=1
        if th>0:
            for w1 in (1.,.1): 
                if box(gc,(h-g)/2,zc,(y-z)/2,th,w1): okb=True; break
        if okb: vol+=(h-g)*(y-z); cmin=min(cmin,th/min(1,h*h+y)); tmin=min(tmin,th); out.append((g,h,z,y,th)); small=(min(small[0],h-g),min(small[1],y-z)); continue
        if cnt>6000 or (h-g)<1e-5: bad=1; print("not covered",(g,h,z,y),lead); break
        # split the direction that is larger relative to the distance from 0
        if SPL[0]: work+=[(g,gc,z,y),(gc,h,z,y)]
        else: work+=[(g,h,z,zc),(g,h,zc,y)]
    print("covering: %d forms, %d boxes, smallest %.1e x %.1e, volume %.9f of %.9f, smallest theta %.2e"%(cnt,len(out),*small,vol,gm*ZM,tmin))
    # 3. z>=ZM: -Re<L(u,v),(u,b v)> >= (z-ap-th)|u|^2-2b|u||v|+b(1-th)|v|^2
    th=.1; big=(ZM-ap-th)*b*(1-th)>b*b; cN=min(-c20,-c01)*.5; c=min(cmin,cN,.1)
    print("RESULT wave train%s: Re lam <= -%.3f min(1, g^2+l^2) for all g in [-k/2,k/2], l real; c_g=%.5f d_par=%.4f d_perp=%.4f; %.0f s: %s"%(" control" if ctl else "",c,cg,-c20,-c01,time.time()-t0,"PASS" if big and not bad and ok else "FAIL"))
main()
