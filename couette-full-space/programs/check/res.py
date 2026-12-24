"""Floating point, own transform code: dual norms (all test functions of the class: complete range of l, n, j that the products reach) of the residual of the stored flow (res.py FLOW) or of the stored modes of a class (res.py ASA ...),
pairings, overlaps, the functionals f_ji, sup norms on the grid. To be compared with logs/DATA1.log, logs/DATA2.log."""
from base import *
import scipy.fft as sf
c_=sys.argv[1];FL=c_=='FLOW';si,ss=(1,1) if FL else CLS[c_];XZc=setclass('SSS' if FL else c_)
L,N,J=(40,44,98) if FL else (34,38,90);da=(49+49) if FL else (49+38);Q=(da+J+2)//2+2;yn,w=gauss(Q);F=prof(J,yn);y=np.array([float(t.mid()) for t in yn]);nx,nz=(84,90) if FL else (72,80)
class Cl:
    def __init__(S,XZ,ss):
        S.mask=np.zeros((2,L+1,N+1,J+1),bool);S.fac=np.zeros((2,2,L+1,N+1,2,3),complex);S.sup=[]
        for ty in (0,1):
            for l in range(L+1):
                for n in range(N+1):
                    for p in (0,1):
                        t=XZ(ty,l,n,p)
                        if t is None: continue
                        S.mask[ty,l,n,p::2]=1;S.mask[ty,l,n,:2-ty]=0
                        for i,s in enumerate((1,-1) if l else (1,)):
                            h=core.hat(ty,l,n,t,s,1) if l+n else ([(1.,0),None,None] if ss>0 else [None,None,(1.,0)])
                            for a in range(3): S.fac[ty,p,l,n,i,a]=h[a][0] if h[a] else 0.
lp=np.arange(L+1);lm=(-lp)%nx;kx=1j*al*np.r_[np.arange(nx//2),np.arange(-nx//2,0)][:,None,None,None];kz=1j*ga*np.arange(nz//2+1)[None,:,None,None];ph=lambda h:sf.irfft(sf.ifft(h,axis=0),nz,axis=1)*nx*nz
def synth(S,x):
    V=np.zeros((nx,nz//2+1,3,Q),complex);D=np.zeros_like(V)
    for ty in (0,1):
        for p in (0,1):
            P=[x[ty][:,:,p::2]@F[3*ty+c][p::2] for c in range(3-ty)]
            for i,ix in enumerate((lp,lm)):
                for a in range(3):
                    f=S.fac[ty,p,:,:,i,a][:,:,None]
                    if f.any(): e=1 if (ty==0 and a!=1) else 0;V[ix,:N+1,a]+=f*P[e];D[ix,:N+1,a]+=f*P[e+1]
    return ph(V),[ph(kx*V),ph(D),ph(kz*V)]
def proj(S,f):
    h=sf.fft(sf.rfft(f,axis=1),axis=0)/nx/nz;g=np.zeros((2,L+1,N+1,J+1));wt=(1+(np.arange(N+1)>0))[None,:,None]
    for ty in (0,1):
        for p in (0,1):
            for a in range(3):
                e=1 if (ty==0 and a!=1) else 0;r=0.
                for i,ix in enumerate((lp,lm)): r=r+(S.fac[ty,p,:,:,i,a][:,:,None].conj()*h[ix,:N+1,a]).real
                g[ty][:,:,p::2]+=wt*((r*w)@F[3*ty+e][p::2].T)
    return g*S.mask
l=np.arange(L+1)[:,None,None];n=np.arange(N+1)[None,:,None];k2=(al*l)**2+(ga*n)**2;mu=(1.+(l>0))*(1+(n>0));k2i=np.where(k2>0,k2,1.);PP=[(F[c]*w)@F[c].T for c in range(4)]
gram=lambda S,x:np.stack([(x[0]/k2i+2*(x[0]@PP[1])+k2*(x[0]@PP[0]))/mu,(x[1]+k2*(x[1]@PP[3]))/mu])*S.mask
mass=lambda S,x:np.stack([((x[0]@PP[1])/k2i+x[0]@PP[0])/mu,(x[1]@PP[3])/mu])*S.mask
def dual(S,g):
    s=0.;I=np.eye(J+1)
    for ty in (0,1):
        for a in range(L+1):
            for b in range(N+1):
                h=S.mask[ty,a,b]
                if h.any(): K=float(k2[a,b,0]) if a<L+1 else 0.;G=((I/(K or 1.)+2*PP[1]+K*PP[0]) if ty==0 else I+K*PP[3])/float(mu[a,b,0]);v=g[ty,a,b][h];s+=v@np.linalg.solve(G[np.ix_(h,h)],v)
    return math.sqrt(s)
def arr(S,C):
    x=np.zeros((2,L+1,N+1,J+1))
    for k,v in C.items(): assert S.mask[k];x[k]=v
    return x
adv=lambda a,D:sum(a[:,:,d,None]*D[d] for d in range(3));tr=lambda a,D:np.stack([(a*D[d]).sum(2) for d in range(3)],2)
B=Cl(makeXZ(1,1),1);xs=arr(B,SOL);U,DU=synth(B,xs)
if FL:
    hi=arr(B,{k:v for k,v in SOL.items() if not core.inside(k,(14,17,32))});vh=synth(B,hi)[0];sup=math.sqrt((vh**2).sum(2).max());del vh
    nrm=lambda x:math.sqrt((x*gram(B,x)).sum());x1=xs.copy();x1[:,0]=0;x2=xs.copy();x2[:,:,0]=0;U[:,:,0]+=y;DU[1][:,:,0]+=1;f=np.zeros_like(U)
    for d in range(3): f+=U[:,:,d,None]*DU[d];DU[d]=None
    note('RESULT residual of the flow %.3e, |u_h| %.9f, x-dependent %.6f z-dependent %.6f, sup of the part cut off (grid) %.3e'%(dual(B,gram(B,xs)+RE*proj(B,f)),nrm(xs),nrm(x1),nrm(x2),sup));sys.exit()
U[:,:,0]+=y;DU[1][:,:,0]+=1;C=Cl(XZc,ss);nq=len(MU[c_]);X=[[arr(C,field('eig_%s.npz'%c_,2*q+s)) for s in (0,1)] for q in range(nq)];G=np.array([[(X[j][0]*mass(C,X[i][1])).sum() for i in range(nq)] for j in range(nq)])
for j in range(nq):
    for s in (0,1):
        x=X[j][s];v,Dv=synth(C,x);f=adv(U,Dv)+adv(v,DU) if s==0 else -adv(U,Dv)+tr(v,DU);sup=math.sqrt((v**2).sum(2).max());del v,Dv;g=gram(C,x)+RE*proj(C,f)-MU[c_][j]*mass(C,x);del f
        chk();note('  %s pair %d side %d: residual %.3e norm %.6f sup (grid) %.4f paired with the other side'%(c_,j,s,dual(C,g),math.sqrt((x*gram(C,x)).sum()),sup),' '.join('%.1e'%abs((g*X[i][1-s]).sum()) for i in range(nq)))
del U,DU;fm=np.zeros((nq,nq))
for j in range(nq):
    p,Dp=synth(C,X[j][0])
    for i in range(nq): q_,Dq=synth(C,X[i][1]);fm[j,i]=dual(B,RE*proj(B,tr(q_,Dp)-adv(p,Dq)))
note('RESULT residuals class %s: overlaps'%c_,G.tolist(),'|f_ji|',np.round(fm,4).tolist())
