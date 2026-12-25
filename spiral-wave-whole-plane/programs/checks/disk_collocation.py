"""Section 9.5, no part of the proof: floating-point solver for a DISK r<R with Neumann condition (spectral elements in r by collocation, Fourier in theta), written separately from programs 1 and 2.
Unknown u(r,theta) in rotating frame + omega; v=(1-om d_theta)^-1 u. Lap u + om u_theta + f(u,v)=0, phase condition Im of one mode at one radius.
Real unknowns: cos/sin coefficients per radius. Block elimination by element. 
usage: python3 disk_collocation.py R M p START.npz   (M: angular modes, p: degree of the elements; START.npz = data/start.npz, only a starting value, disturbed on purpose)"""
import numpy as np, sys, time, resource
R=float(sys.argv[1]); M=int(sys.argv[2]); p=int(sys.argv[3])
a_,b_,e_=.8,.05,.03; t0=time.time()
def cheb(n):
    x=np.cos(np.pi*np.arange(n+1)/n); c=np.r_[2,np.ones(n-1),2]*(-1)**np.arange(n+1); X=np.tile(x,(n+1,1)).T; dX=X-X.T
    D=np.outer(c,1/c)/(dX+np.eye(n+1)); D-=np.diag(D.sum(1)); return D,x
Nt=4*M; Nt=max(Nt,3*M+4); th=2*np.pi*np.arange(Nt)/Nt; m=np.arange(M+1); NR=2*M+1
# basis columns: 1, cos m, sin m
C=np.concatenate([np.ones((Nt,1)),np.cos(np.outer(th,m[1:])),np.sin(np.outer(th,m[1:]))],1); Ci=np.concatenate([np.ones((1,Nt))/Nt,2*np.cos(np.outer(m[1:],th))/Nt,2*np.sin(np.outer(m[1:],th))/Nt])
mm=np.r_[0,m[1:],m[1:]].astype(float)
def Tm():  # d/dtheta on coefficients
    T=np.zeros((NR,NR)); i=np.arange(1,M+1); T[i,M+i]=i; T[M+i,i]=-i; return T
T=Tm(); I=np.eye(NR)
def Kom(om): K=np.linalg.inv(I-om*T); return K, K@T@K          # K and dK/dom
def f(u,v): w=u-(v+b_)/a_; t=u*(1-u); return t*w/e_,((1-2*u)*w+t)/e_,-t/(a_*e_)
# elements: [0,1] by parity on [-1,1] with 2q points; then unit-ish elements
q=p+3; D2,x2=cheb(2*q-1); rc=x2[:q][::-1]                          # 0<r<=1 ascending
def fold(A,par): B=A[:q,:q]+par*A[:q,::-1][:,:q]; return B[::-1,::-1]   # x2 descending: first q positive; mirror index 2q-1-i
D2sq=D2@D2; Dce=fold(D2,1),fold(D2,-1); DDce=fold(D2sq,1),fold(D2sq,-1)
ne=int(round((R-1)*2)); hh=(R-1)/ne; D,x=cheb(p); D=D[::-1,::-1]*2/hh; x=x[::-1]; DD=D@D
rad=[rc]+[1+hh*(j+(x+1)/2) for j in range(ne)]
par=(mm%2).astype(int)
def ops(el):                                               # per angular index: matrix of Lap (without om d_theta), and derivative
    if el==0:
        L=np.zeros((NR,q,q)); D1=np.zeros((NR,q,q))
        for i in range(NR): D1[i]=Dce[par[i]]; L[i]=DDce[par[i]]+D1[i]/rc[:,None]-np.diag(mm[i]**2/rc**2)
        return L,D1
    r=rad[el]; L=np.array([DD+D/r[:,None]-np.diag(k*k/r**2) for k in mm]); return L,np.array([D]*NR)
OP=[ops(j) for j in range(ne+1)]
# ---- start (floating data, disturbed below)
z=np.load(sys.argv[4])
U=z["U"]; h=float(z["h"]); n=U.shape[1]; k=float(z["k"]); be=float(z["be"]); om=float(z["om"]); rr=(np.arange(len(U))+.5)*h; q_=np.sqrt(rr*rr+2.25); phic=k*(q_-1.5)+be*.5*np.log(1+rr*rr/2.25)
F=np.fft.fft(U,axis=1)/n; mk=np.fft.fftfreq(n,1/n); F=F*np.exp(1j*mk*phic[:,None]); F[:,n//2]=0
pa=(-1.)**np.abs(mk); rrx=np.r_[-rr[7::-1],rr]; Fx=np.vstack([F[7::-1]*pa,F])
def spl(r):
    o=np.zeros((len(r),F.shape[1]),complex)
    for i,x_ in enumerate(r):
        j=int(np.clip(np.searchsorted(rrx,x_)-4,0,len(rrx)-8)); t=rrx[j:j+8]; w=np.array([np.prod([(x_-t[l])/(t[n_]-t[l]) for l in range(8) if l!=n_]) for n_ in range(8)]); o[i]=w@Fx[j:j+8]
    return o
rng=np.random.default_rng(1)
def start(r):
    G=spl(r)*(1+0*r[:,None]); o=np.zeros((len(r),NR)); K=min(M,n//2-1); o[:,0]=G[:,0].real; o[:,1:K+1]=2*G[:,1:K+1].real; o[:,M+1:M+K+1]=-2*G[:,1:K+1].imag; return o
u=[start(r) for r in rad]; om=om+1e-3
if ne: 
    for j in range(ne+1): u[j]=u[j]*(1+1e-3*np.cos(rad[j]))[:,None]     # deliberately disturbed
def residual(u,om):
    K,Kp=Kom(om); res=[]; pots=[]
    for j,c in enumerate(u):
        L,_=OP[j]; ug=c@C.T; vg=(c@K.T)@C.T; ff,fu,fv=f(ug,vg); g=np.einsum("iab,bi->ai",L,c)+om*c@T.T+ff@Ci.T; dom=c@T.T+(fv*((c@Kp.T)@C.T))@Ci.T; res.append(g); pots.append((fu,fv,dom))
    return res,pots,K
ref=None; mph=1; iph=(1,q-1,M+1)                           # phase condition: sine coefficient of mode 1 at r=1 fixed
val0=u[0][-1][M+1]
for it in range(12):
    res,pots,K=residual(u,om); 
    # block elimination left to right: unknown per element j: interior+right node; interface continuity of value and derivative
    # element 0: rows: collocation at the q-1 interior nodes; carries  A0*u_int + B0*u_right
    S=None; store=[]
    def blk(j,rows):                                      # Jacobian rows (collocation points) x all nodes, ordered node-major
        L,_=OP[j]; fu,fv,dom=pots[j]; nn=len(rad[j]); J=np.zeros((len(rows)*NR,nn*NR)); JR=J.reshape(len(rows),NR,nn,NR)
        for i in range(NR): JR[:,i,:,i]+=L[i][rows]
        for a,ro in enumerate(rows): JR[a,:,ro,:]+=om*T+Ci@(fu[ro][:,None]*C)+Ci@(fv[ro][:,None]*(C@K))
        return J,dom[rows].reshape(-1),res[j][rows].reshape(-1)
    # state at interface: derivative as affine function of value and domega: d = P y + s dom + t
    J,do,rs=blk(0,np.arange(q-1)); ni=(q-1)*NR; X=np.linalg.solve(J[:,:ni],np.column_stack([J[:,ni:],do,rs])); store.append(X)
    def dmat(j,row): 
        _,D1=OP[j]; nn=len(rad[j]); E=np.zeros((NR,nn,NR)); 
        for i in range(NR): E[i,:,i]=D1[i][row]
        return E.reshape(NR,nn*NR)
    E=dmat(0,q-1); dcur=E@u[0].reshape(-1); P=E[:,ni:]-E[:,:ni]@X[:,:NR]; sv=-E[:,:ni]@X[:,NR]; tv=dcur-E[:,:ni]@X[:,NR+1]
    for j in range(1,ne+1):
        J,do,rs=blk(j,np.arange(1,p)); El=dmat(j,0); dl=El@u[j].reshape(-1)
        # unknown: node0 (interface value), nodes 1..p-1, node p.  rows: derivative match + collocation
        top=El.copy(); top[:,:NR]-=P; A=np.vstack([top,J]); rhs=np.r_[dl-tv,rs]; dov=np.r_[-sv,do]; n1=p*NR
        X=np.linalg.solve(A[:,:n1],np.column_stack([A[:,n1:],dov,rhs])); store.append(X); E=dmat(j,p); dcur=E@u[j].reshape(-1)
        P=E[:,n1:]-E[:,:n1]@X[:,:NR]; sv=-E[:,:n1]@X[:,NR]; tv=dcur-E[:,:n1]@X[:,NR+1]
    # boundary: derivative 0 at R:  P y + sv dom + tv =0;  y=-(P^-1)(sv dom+tv); phase condition gives dom: two back substitutions
    Pi=np.linalg.solve(P,np.column_stack([sv,tv]))
    def back(dom_,inh):
        y=-(Pi[:,0]*dom_+Pi[:,1]*inh); out=[None]*(ne+1)
        for j in range(ne,-1,-1):
            X=store[j]; w=-(X[:,:NR]@y+X[:,NR]*dom_+X[:,NR+1]*inh); out[j]=np.r_[w,y].reshape(-1,NR); y=out[j][0] if j else None
        return out
    B1=back(1.,0.); B0=back(0.,1.); g=lambda o:o[0][q-1][M+1]; dom_=(val0-u[0][q-1][M+1]-g(B0))/g(B1); du=[x+dom_*y for x,y in zip(B0,B1)]
    st=max(abs(z).max() for z in du); u=[x+y for x,y in zip(u,du)]; om+=dom_; print("it %d residual %.2e step %.2e omega %.14f  (%.0f s, %.0f MB)"%(it,max(abs(r_[1:-1]).max() for r_ in res),st,om,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == "darwin" else 10)),flush=True)
    if st<3e-11: break
print("top modes size %.1e"%max(abs(x[:,[M,2*M]]).max() for x in u)); print("RESULT R=%g M=%d p=%d omega=%.13f"%(R,M,p,om))
