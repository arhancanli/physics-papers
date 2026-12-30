# Program 2, three-body part: inequality (I) at ONE value of q, with error terms (written from the statement only).
# upper bound of sup -X_q/(w S/4):  theta (Gram matrix with a majorant of M^-1) + max(tau, blocks j>Jc, tail in j) + eps (interpolation, cut-off, angle)
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
for v_ in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(v_,'1')
import numpy as np, time, resource; np.seterr(over='ignore',invalid='ignore')
from p2_base import TT,NT,AL,FS,cg,ylm,gvec,TI,TIN,IX,UI,TM,NM,basis,cells,D0,PAR,FSIGN
from math import pi,sqrt,factorial
U=1.12e-16; RND=2e-6 # RND: rounding of the kernel per partial wave (rounding lemma, t_rounding.py)
def top(A,add=0.):
    """proved upper bound of the largest eigenvalue of the symmetric matrix of doubles A: if the Cholesky factorisation of (t-c)-A runs to the end, c=2(n+2)U trace(t-A)>=gamma/(1-gamma) trace, then A<=t (Rump 2006). The eigenvalue routine only proposes t."""
    n=len(A); t0=float(np.linalg.eigvalsh(A)[-1]); h=1e-10*(1+abs(t0)); D=np.arange(n)
    for _ in range(30):
        t=t0+h; z=t-np.diag(A); c=2.5*(n+2)*U*np.abs(z).sum()
        if z.min()>c:
            Z=-A; Z[D,D]=z-c
            try: np.linalg.cholesky(Z); return t+add
            except np.linalg.LinAlgError: pass
        h*=3
    return 9.
LC={0:1.,1:1.,2:1.5,3:2.5}
GRP=[[t for t in range(NT) if TT[t][0]==n] for n in dict.fromkeys(x[0] for x in TT)]
MULT=np.array([(2*t[2]+1)/(4*pi) for t in TT])
# ---- H(kappa^2)=int g g^T/(k^2+kappa^2) dk , D(kappa)-D(0)=kappa^2 H
def kgrid(kmin): # graded towards 0 with ratio 2 down to kmin/8
    b=[36.,28,22,17,13,10,7.5,5.5,4,3,2.2,1.6,1.1,.75,.5]
    while b[-1]>kmin/8: b.append(b[-1]/2)
    return cells([0.]+b[::-1],14)
def Hmat(k2): # array of kappa^2>0
    k2=np.atleast_1d(np.asarray(k2,float)); k,w=kgrid(min(1.,sqrt(k2.min()))); e=np.exp(-k[:,None]**2*AL); R=[[k**l*(e@c) for l,c in zip(TT[t][3],TT[t][4])] for t in range(NT)]
    o=np.zeros((len(k2),NT,NT)); K=w[None,:]/(k[None,:]**2+k2[:,None])
    for g in GRP:
        for t in g:
            for u in g: o[:,t,u]=K@sum(x*y for x,y in zip(R[t],R[u]))
    return o
# ---- lower bounds of the weight on boxes [a1,a2]x[c1,c2]
def dist(s,a1,a2): return np.maximum(0,np.maximum(a1-s,s-a2))
def Slow(q,a1,a2,c1,H2): # S >= D0 + (P^2)_min/2 H(kappa_max^2)
    s=2*q/3; p=(dist(s,a1,a2)**2+2*a1*s*(1+c1))/2; return D0+p[...,None,None]*H2
def wlow(q,a1,a2,c2): y=dist(q/3,a1,a2)**2+2*a1*q/3*(1-c2); return 1+.5*(y-q*q)/(y+q*q) if q>0 else 1.5*np.ones_like(y)
def diaglow(S): # S >= diag(result) for 2x2 or 1x1 blocks
    d=np.einsum('...tt->...t',S).copy()
    for g in GRP:
        if len(g)==2: r=np.abs(S[...,g[0],g[1]])/np.sqrt(d[...,g[0]]*d[...,g[1]]); d[...,g[0]]*=1-r; d[...,g[1]]*=1-r
    return d
CB=np.array([-1,-.998,-.994,-.988,-.98,-.97,-.955,-.935,-.91,-.88,-.84,-.79,-.72,-.63,-.52,-.4,-.25,-.1,.1,.3,.5,.7,.85,1.])
def cellweights(q,br,nsub=24): # per cell: max over directions of 1/m_t, and rms over directions (sup over a in the cell)
    Wm=[];Wr=[]
    for a,b in zip(br[:-1],br[1:]):
        e=np.linspace(a,b,nsub+1); a1,a2=e[:-1],e[1:]; H=Hmat(.75*a2**2+2*q*q/3); A1,C1=np.meshgrid(a1,CB[:-1],indexing='ij'); A2,C2=np.meshgrid(a2,CB[1:],indexing='ij')
        m=diaglow(Slow(q,A1,A2,C1,H[:,None]))*wlow(q,A1,A2,C2)[...,None]/4; Wm.append((1/m).max((0,1))); Wr.append(np.sqrt((((1/m)**2)*(np.diff(CB)/2)[None,:,None]).sum(1)).max(0))
    return np.array(Wm),np.array(Wr)
def tailweights(q,R): # a>R (R>2q assumed for the tail; else coarse)
    a1=np.array([R,1.5*R,3*R]); a2=np.array([1.5*R,3*R,1e6*R]); H=Hmat(.75*a2**2+2*q*q/3); H[-1]*=0; m=diaglow(Slow(q,a1[:,None],a2[:,None],CB[None,:-1],H[:,None]))*wlow(q,a1[:,None],a2[:,None],CB[None,1:])[...,None]/4; return (1/m).max((0,1))
# ---- majorants
def rhoC(kk,nH,W): # sum_t W_t (sum_l sqrt(mult lc) nH^(l/2) sum|c|e^{-al kk})^2 ; kk may be negative
    e=np.exp(np.minimum(-kk[...,None]*AL,600)); o=0
    for t in range(NT):
        s=0
        for l,c in zip(TT[t][3],TT[t][4]): s=s+sqrt(MULT[t]*LC[l])*nH**(l/2)*(e@np.abs(c))
        o=o+W[...,t]*s*s
    return o
def lowq(p1,p2,r1,r2,x1): return np.maximum(0,np.maximum(p1-r2,r1-p2))**2+2*p1*r1*(1+x1)          # min of |p|^2+|r|^2+2 p r x
def upq(p2,r2,p1,r1,x2): return p2**2+r2**2+2*np.where(x2>=0,p2*r2,p1*r1)*x2
XB=np.array([-1,-.99,-.97,-.94,-.9,-.84,-.76,-.66,-.54,-.4,-.25,-.1,.1,.3,.5,.75,1.])
def bandsum(A1,A2,Y,sg,b1,b2,wb,Wa,Wb,E): # sum over b boxes and x boxes of |a|^2 b^2 rho rho/T^2 ; A1<=|Re a|<=A2, |Im a|<=Y, sg=sign of Re a (0: unknown)
    A1,A2,Y=[np.asarray(z,float)[:,None,None] for z in (A1,A2,Y)]; sg=np.asarray(sg)[:,None,None]; B1,B2,wb=[z[None,:,None] for z in (b1,b2,wb)]; x1,x2=XB[None,None,:-1],XB[None,None,1:]
    y1=np.where(sg>0,x1,np.where(sg<0,-x2,-1.)); y2=np.where(sg>0,x2,np.where(sg<0,-x1,1.))
    k12=lowq(B1,B2,A1/2,A2/2,y1)-Y**2/4; n12=upq(B2,A2/2,B1,A1/2,y2)+Y**2/4; k13=lowq(A1,A2,B1/2,B2/2,y1)-Y**2; n13=upq(A2,B2/2,A1,B1/2,y2)+Y**2
    T=np.maximum(0,np.maximum(A1-B2,B1-A2))**2+A1*B1*(2+y1)+E-Y**2; ok=(T>0).all((1,2)); T=np.where(T>0,T,1.)
    v=8*pi*pi*(A2**2+Y**2)*rhoC(k12,n12,Wa)*rhoC(k13,n13,Wb[None,:,None,:])/T**2*(x2-x1)*wb; v=v.sum((1,2)); return np.where(ok,v,np.inf)
def interp_err(br,Wr,p,E,bb,tol=None): # E1a^2+... ; bb = (b1,b2,weight b^2 db, cell index)
    tot=0; out=[]
    for n,(a,b) in enumerate(zip(br[:-1],br[1:])):
        c,h=(a+b)/2,(b-a)/2; best=np.inf; cand=[]
        for rho in (1.6,2,2.5,3.2,4,5,6.5,8.5,11,15,20):
            f=np.linspace(0,pi,25); f1,f2=f[:-1],f[1:]; re=c+h*(rho+1/rho)/2*np.cos(f); r2,r1=re[:-1],re[1:]; Y=h*(rho-1/rho)/2*np.where((f1<=pi/2)&(f2>=pi/2),1.,np.maximum(np.sin(f1),np.sin(f2)))
            sg=np.where(r1>=0,1,np.where(r2<=0,-1,0)); A1=np.where(sg==0,0,np.minimum(abs(r1),abs(r2))); A2=np.maximum(abs(r1),abs(r2)); B=bandsum(A1,A2,Y,sg,bb[0],bb[1],bb[2],Wr[n],Wr[bb[3]],E).max()
            cand.append(32*h*B/(1-1/rho)**2*np.array([rho**(-2.*z) for z in range(4,25)]))
        cand=np.min(cand,0)
        if tol: z=next((i for i in range(21) if cand[i]<=tol**2),20); PP[n]=max(PP.get(n,4),z+4); best=cand[z]
        else: best=cand[p[n]-4]
        tot+=best; out.append(best)
    return sqrt(tot),np.sqrt(out)
PP={}
# ---- upper bounds of mult_t sum_l |(k d/dk)^i g_tl|^2 on ranges of k, i=0,1,2 (table with second-derivative margin, range maximum by powers of two)
DK=.004; NK=12000
def _tab():
    k=np.arange(NK+1)*DK; e=np.exp(-k[:,None]**2*AL); out=np.zeros((3,NT,NK))
    for t in range(NT):
        for l,c in zip(TT[t][3],TT[t][4]):
            x=k[:,None]**2*AL; d1=(l-2*x); d2=d1**2-4*x; pw=k**l
            for i,f in enumerate((np.ones_like(x),d1,d2)):
                v=np.abs(pw*((f*e)@c)); up=DK**2/8*(((x+1)**(i+1)*(l+2*i+3)**(i+2)*8*AL*e)@np.abs(c))*(1+k)**l*4  # crude bound of the second derivative on the cell
                u=np.maximum(v[:-1],v[1:])+np.maximum(up[:-1],up[1:])*2; out[i,t]+=MULT[t]*u*u
    return out
LV=[_tab()]
while (1<<len(LV))<NK: q_=LV[-1]; h_=1<<(len(LV)-1); n_=np.maximum(q_[:,:,:],np.concatenate([q_[:,:,h_:],np.zeros((3,NT,h_))],2)); LV.append(n_)
LV=np.array(LV)
def rhoR(i,k1,k2,W): # sum_t W_t max over k in [k1,k2]
    a=np.minimum((np.maximum(k1,0)/DK).astype(int),NK-1); b=np.minimum((k2/DK).astype(int),NK-1); n=b-a+1; lev=np.log2(n).astype(int); far=k1>NK*DK-1; o=0
    for t in range(NT): o=o+W[...,t]*np.maximum(LV[lev,i,t,a],LV[lev,i,t,b+1-(1<<lev)])
    return np.where(far,1e-16*W.max(),o) # k>48: true value below 1e-20
XF=np.concatenate([-1+np.array([0,.0003,.0007,.0012,.002,.003,.0045,.007,.01,.015,.022,.032,.046,.065,.09,.125,.17,.23,.31,.41,.53,.67,.83,1.,1.2,1.4,1.6,1.8,2.])])
def realband(a1,a2,b1,b2,wab,Wa,Wb,Emin,der=False,s1=1.,s2=1.): # rows of a boxes; s1,s2: range of the scale factor q/q1
    v=0
    for x1,x2 in zip(XF[:-1],XF[1:]):
        l12=np.sqrt(lowq(b1,b2,a1/2,a2/2,x1))*s1; u12=np.sqrt(upq(b2,a2/2,b1,a1/2,x2))*s2; l13=np.sqrt(lowq(a1,a2,b1/2,b2/2,x1))*s1; u13=np.sqrt(upq(a2,b2/2,a1,b1/2,x2))*s2
        T=dist(0,0*a1,0*a1)+np.maximum(0,np.maximum(a1-b2,b1-a2))**2+a1*b1*(2+x1)+Emin; A=[np.sqrt(rhoR(i,l12,u12,Wa)) for i in ((0,1,2) if der else (0,))]; B=[np.sqrt(rhoR(i,l13,u13,Wb)) for i in ((0,1,2) if der else (0,))]
        z=A[0]*B[0] if not der else A[0]*B[0]+2*(A[1]*B[0]+A[0]*B[1])+A[2]*B[0]+2*A[1]*B[1]+A[0]*B[2]; v=v+(z/T)**2*(x2-x1)
    return 4*pi*pi*(v*wab).sum()
def cutoff_err(q,R,br,Wr,E): # HS norm of the part a>R, all b up to 4.3 R; radii above 72: norm below 1e-9, t_tail.py
    Wt=tailweights(q,R); a=R*1.05**np.arange(0,31); a=np.unique(np.concatenate([np.arange(R,R*1.5,.35),a[a>R*1.5]])); b=np.unique(np.concatenate([np.arange(0,1.2*R,.15),np.arange(1.2*R,a[-1],.35)])); ce=np.clip(np.searchsorted(br,(b[:-1]+b[1:])/2)-1,0,len(br)-2); Wb=np.where((b[:-1]<R)[:,None],Wr[ce],Wt); wb=(b[1:]**3-b[:-1]**3)/3; v=0
    for a1,a2 in zip(a[:-1],a[1:]): g=np.ones(len(b)-1,bool); v+=realband(np.full(g.sum(),a1),np.full(g.sum(),a2),b[:-1][g],b[1:][g],wb[g]*(a2**3-a1**3)/3,Wt[None,:],Wb[g],E)
    return sqrt(v)
# ---- blocks at the nodes
XC=np.array([-1,-.99,-.95,-.85,-.6,-.1,1.])
def nodes(br,ps): z=[leg_(a,b,n) for a,b,n in zip(br[:-1],br[1:],ps)]; return np.concatenate([u[0] for u in z]),np.concatenate([u[1] for u in z]),np.repeat(np.arange(len(br)-1),ps)
def leg_(a,b,n): x,w=np.polynomial.legendre.leggauss(n); return (a+b)/2+(b-a)/2*x,(b-a)/2*w
def setup(q,R,g,wmax,tol):
    E=2*q*q/3; br=breaks(q,R,g,wmax); R=br[-1]; Wm,Wr=cellweights(q,br); nb=60; e=np.unique(np.concatenate([np.linspace(a,b,1+max(3,int(nb*(b-a)/R)+3)) for a,b in zip(br[:-1],br[1:])])); ce=np.clip(np.searchsorted(br,(e[:-1]+e[1:])/2)-1,0,len(br)-2); PP.clear(); e1a,_=interp_err(br,Wr,None,E,(e[:-1],e[1:],(e[1:]**3-e[:-1]**3)/3,ce),tol); ps=[PP[n] for n in range(len(br)-1)]; r,wr,cell=nodes(br,ps); e1b,_=interp_err(br,Wr,ps,E,(r,r,r*r*wr,cell)); return E,br,R,Wm,Wr,ps,r,wr,cell,e1a,e1b
def blocks(r,cell,E,J2,nx,js=None):
    x,wx=cells(XC,nx); sx=np.sqrt((1-x)*(1+x)); nr=len(r); Y=ylm((J2+5)//2+1,x,sx); js=js or list(range(1,J2+1,2)); Is=(1,3,5); C={};LL={}
    for I in Is:
        for I_ in Is:
            cols=[];lab=[]
            for j in js:
                for l in range(abs(j-I)//2,(j+I)//2+1):
                    for l_ in range(abs(j-I_)//2,(j+I_)//2+1):
                        z=np.zeros((I+1,I_+1,len(x)))
                        for im,m in enumerate(range(-I,I+1,2)):
                            if abs(m)>j: continue
                            L=cg(I,m,2*l,0,j,m)*sqrt((2*l+1)/(4*pi))
                            for i_,n in enumerate(range(-I_,I_+1,2)):
                                mu=(m-n)//2
                                if abs(mu)<=l_: z[im,i_]=L*cg(I_,n,2*l_,m-n,j,m)*Y[l_,mu]*wx*8*pi*pi/(j+1)
                        cols.append(z.ravel()); lab.append((j,l,l_))
            C[I,I_]=np.array(cols).T; LL[I,I_]=lab
    pos={}; BS={}
    for j in js:
        for p in (1,-1):
            BS[j,p]=basis(j,p)
            for n,(t,I,l) in enumerate(BS[j,p]): pos[j,t,I,l]=(p,n)
    out={k:np.zeros((len(b),nr,len(b),nr)) for k,b in BS.items()}; tot=np.zeros((NT,NT,nr,nr)); offI={}; o=0
    for (t,I) in TI: offI[t,I]=o; o+=I+1
    def g2(k2): e=np.exp(-k2[...,None]*AL); return np.stack([MULT[t]*sum((k2**(l))*(e@c)**2 for l,c in zip(TT[t][3],TT[t][4])) for t in range(NT)],-1)
    for ia,a in enumerate(r):
        for s0 in range(ia,nr,8):
            ib=np.arange(s0,min(nr,s0+8)); b=r[ib][:,None]; T=a*a+b*b+a*b*x+E; g12=gvec(-b*sx,-(b*x+a/2)); g13=gvec(-b*sx/2,-(a+b*x/2)); nb=len(ib)
            K=np.einsum('bxisu,bxjsv->bxivju',g12,g13).reshape(nb,len(x),2*NM,2*NM)/T[:,:,None,None]; K=UI.T@K@UI
            q1,q2=g2(b*b+a*a/4+a*b*x),g2(a*a+b*b/4+a*b*x); tot[:,:,ia,ib]=np.einsum('x,bxt,bxu,bx->tub',wx*8*pi*pi*.5,q1,q2,1/T**2)
            for (t,I) in TI:
                for (u,I_) in TI:
                    Z=K[:,:,offI[t,I]:offI[t,I]+I+1,offI[u,I_]:offI[u,I_]+I_+1].transpose(0,2,3,1).reshape(nb,-1)@C[I,I_]
                    for n,(j,l,l_) in enumerate(LL[I,I_]):
                        pa,na=pos[j,t,I,l]; pb,nb_=pos[j,u,I_,l_]
                        if pa==pb: out[j,pa][na,ia,nb_,ib]=Z[:,n]; out[j,pa][nb_,ib,na,ia]=Z[:,n]
    il=np.tril_indices(nr,-1)
    for t in range(NT):
        for u in range(NT): tot[t,u][il]=tot[u,t].T[il]
    return BS,out,tot
def angle_err(r,cell,sq,Wm,E,J2,nx): # error of the Gauss rule in x for blocks j<=J2/2 (operator norm, max weights) and of the total
    a=r[:,None];b=r[None,:]; Err=np.zeros((len(r),len(r))); Et=Err.copy()
    for x1,x2 in zip(XC[:-1],XC[1:]):
        c,h=(x1+x2)/2,(x2-x1)/2; best=np.full(Err.shape,np.inf); bt=best.copy()
        for rho in (1.5,2,2.6,3.5,5,7,10,15,25,40,70):
            z=c+h*(rho*np.exp(1j*np.linspace(0,2*pi,401))+np.exp(-1j*np.linspace(0,2*pi,401))/rho)/2; ch=(np.abs(z-1)+np.abs(z+1)).max()/2+2*pi*h*(rho+1/rho)/2/400; tau=np.arccosh(ch); zl=c-h*(rho+1/rho)/2; zu=c+h*(rho+1/rho)/2
            T=a*a+b*b+E+a*b*np.where(True,zl,0); g=T>0; T=np.where(g,T,1.); c2=np.cosh(2*tau)
            M2=rhoC(b*b+a*a/4+a*b*zl,b*b*c2+a*a/4+a*b*max(zu,0),Wm[cell][:,None,:])*rhoC(a*a+b*b/4+a*b*zl,b*b*c2/4+a*a+a*b*max(zu,0),Wm[cell][None,:,:])/T**2; f=(64/15)*h*rho**(-2.*nx)/(1-rho**-2.)
            best=np.minimum(best,np.where(g,2*pi*np.exp((J2/2+2.5)*tau)*np.sqrt(M2)*f,np.inf)); bt=np.minimum(bt,np.where(g,8*pi*pi*M2*f,np.inf))
        Err+=best; Et+=bt
    return sqrt(((Err*sq[:,None]*sq[None,:])**2).sum()),(Et*(sq[:,None]*sq[None,:])**2).sum()
# ---- Gram matrix with a majorant of M^-1
def lagr(xn,y): # Lagrange matrix from nodes xn to points y
    w=np.array([1/np.prod(xn[i]-np.delete(xn,i)) for i in range(len(xn))]); d=y[:,None]-xn[None,:]; d=np.where(d==0,1e-300,d); L=w/d; return L/L.sum(1)[:,None]
def aboxes(q,br,f):
    s=2*q/3; o=[]
    for n,(a,b) in enumerate(zip(br[:-1],br[1:])):
        e=[a]
        while e[-1]<b*(1-1e-12): step=f*max(.05*s,abs(e[-1]-s)*.6,.02*e[-1]) if s>0 else f*max(.02,.3*e[-1]); e.append(min(b,e[-1]+step))
        if len(e)>2 and e[-1]-e[-2]<.3*(e[-2]-e[-3]): e.pop(-2)
        o+=[(n,x,y) for x,y in zip(e[:-1],e[1:])]
    return o
CG_=np.array([-1,-.993,-.984,-.972,-.957,-.937,-.91,-.873,-.823,-.755,-.66,-.52,-.32,0.,.45,1.])
CHECK=[0.,0.]
def gram(q,br,r,ps,V,SG,BS,m2,fa,nc): # largest eigenvalue of diag(sign) times the Gram matrix with W >= 4 (w S)^-1
    cn,cw=np.polynomial.legendre.leggauss(nc); C1,C2=CG_[:-1],CG_[1:]; nb=len(C1); c=(((C1+C2)/2)[:,None]+((C2-C1)/2)[:,None]*cn).ravel(); wc=(((C2-C1)/2)[:,None]*cw).ravel(); lc=np.tile((1+cn)/2,nb); ib=np.repeat(np.arange(nb),nc)
    keys=[k for k in V if k[0]>=m2]; Nk=[V[k].shape[2] for k in keys]; ofs=np.cumsum([0]+Nk); N=ofs[-1]; Lm=max(b[2] for k in keys for b in BS[k]); Y=ylm(Lm,c,np.sqrt(1-c**2))
    rows=[[(ik,a,I,l) for ik,k in enumerate(keys) for a,(tt,I,l) in enumerate(BS[k]) if tt==t] for t in range(NT)]; ANG=[]
    for t in range(NT):
        Q=np.zeros((len(rows[t]),2,6,len(c)))
        for x,(ik,a,I,l) in enumerate(rows[t]):
            for n in range(-I,I+1,2):
                mu=(m2-n)//2
                if abs(mu)<=l: Q[x,I//2-(1 if TT[t][2] else 0),(n+5)//2]=cg(I,n,2*l,m2-n,keys[ik][0],m2)*sqrt(2*pi)*Y[l,mu]
        ANG.append(Q.reshape(len(rows[t]),12,len(c)))
    PR={(t,u):np.einsum('xsc,ysc->xyc',ANG[t],ANG[u]) for g in GRP for t in g for u in g if t<=u}
    G=np.zeros((N,N)); s=2*q/3; bx=aboxes(q,br,fa); H2=Hmat(np.array([.75*b[2]**2+2*q*q/3 for b in bx])); st=np.cumsum([0]+list(ps)); cc=CG_
    for ibx,(n,a1,a2) in enumerate(bx):
        p=ps[n]; gx,gw=np.polynomial.legendre.leggauss(p); cell=slice(st[n],st[n+1]); an=(a1+a2)/2+(a2-a1)/2*gx; wa=(a2-a1)/2*gw; La=lagr(r[cell],an); ta=(1+gx)/2; H=H2[ibx]
        VT=[np.zeros((len(rows[t]),p,N)) for t in range(NT)]
        for ik,k in enumerate(keys):
            z=np.einsum('yn,anv->ayv',La,V[k][:,cell])
            for t in range(NT):
                for x,(i_,a,I,l) in enumerate(rows[t]):
                    if i_==ik: VT[t][x,:,ofs[ik]:ofs[ik+1]]=z[a]
        # majorant of S^-1: bilinear from corners with fixed H, plus (h^2/8) sup S^-1 H S^-1 ; 1/w: chord in c of the maximum over a
        def Sinv(a): return np.linalg.inv(D0+((a*a+2*a*s*cc+s*s)/2)[...,None,None]*H)
        Sa=Sinv(a1); Sb=Sinv(a2); pm=(dist(s,a1,a2)**2+2*a1*s*(1+cc[:-1]))/2; Sm=np.linalg.inv(D0+pm[:,None,None]*H); corr=(a2-a1)**2/8*(Sm@H@Sm); om=4/wlow(q,np.full(len(cc),a1),np.full(len(cc),a2),cc)
        l1=lc[:,None,None,None]; la=ta[None,:,None,None]; W=((1-l1)*((1-la)*Sa[ib][:,None]+la*Sb[ib][:,None])+l1*((1-la)*Sa[ib+1][:,None]+la*Sb[ib+1][:,None])+corr[ib][:,None])*((1-lc)*om[ib]+lc*om[ib+1])[:,None,None,None]
        if m2==1:
            for i in range(nb): # raw check of the majorant: W - 4 (w S)^-1 >= 0
                if (ibx*7+i)%11: continue
                ci=i*nc+(ibx+i)%nc; yi=(ibx*3+i)%p; aa=an[yi]; Pr=(aa*aa+2*aa*s*c[ci]+s*s)/2; y3=aa*aa-2*aa*q/3*c[ci]+q*q/9; wr_=1+.5*(y3-q*q)/(y3+q*q) if q>0 else 1.5; raw=np.linalg.inv(D0+Pr*Hmat(.75*aa*aa+2*q*q/3)[0])*4/wr_; ch=np.linalg.cholesky(raw); z_=np.linalg.eigvalsh(np.linalg.solve(ch,np.linalg.solve(ch,W[ci,yi]).T)); CHECK[0]=max(CHECK[0],1-z_[0]); CHECK[1]=max(CHECK[1],z_[-1]-1)
        W=W*(wc[:,None]*wa[None,:])[...,None,None]
        for (t,u),P in PR.items():
            B=np.tensordot(P,W[:,:,t,u],([2],[0]))
            for y in range(p): Z=VT[t][:,y].T@(B[:,:,y]@VT[u][:,y]); G+=Z if t==u else Z+Z.T
    lam=np.concatenate([SG[k] for k in keys]); G=(G+G.T)/2; g0=max(1.,np.diag(G).max()); G[np.arange(N),np.arange(N)]+=1e-6*g0 # covers rounding in G (rounding lemma, part 4) and in the factorisation; a larger Gram matrix only raises the value
    L=np.linalg.cholesky(G); B=(L.T*lam)@L; return top((B+B.T)/2,N*N*U*8*g0),N # Y=F diag(lam) F^T <= theta W^-1  iff  largest eigenvalue of L^T diag(lam) L <= theta
def breaks(q,R=26.,g=1.,wmax=2.2):
    s=2*q/3
    if q==0: b=[0,.05,.15,.35,.7,1.2,1.9,2.9,4.4,6.5]
    elif s<3: b=[0,.5*s,s,1.55*s,2.4*s]
    else: b=[0,1,2,3.2,5,7.5]
    while b[-1]<R-.5: b.append(b[-1]+min(max(.45*b[-1],1.*min(.6,b[-1]))*g,wmax*g))
    return np.array(b)
def bigq(Q): # sup over q>=Q of the ratio through the weighted HS norm
    e=np.unique(np.concatenate([np.arange(0,32,.2),32*1.06**np.arange(0,14)])); a1,a2=e[:-1],e[1:]; w3=(a2**3-a1**3)/3; H=Hmat(.75*a2**2+2*Q*Q/3); s=2*Q/3; c1,c2=CB[:-1],CB[1:]; A1,C1=np.meshgrid(a1,c1,indexing='ij'); A2,C2=np.meshgrid(a2,c2,indexing='ij')
    pk=np.minimum((dist(s,A1,A2)**2+2*A1*s*(1+C1))/2/(.75*A2**2+1.5*s*s),2/7.)*(A2<s/2)  # for a<=s/2 and all larger q: P^2/2kappa^2 >= min(value at Q, 2/7) (interior minimum 2/7 at cos=-2/7, s=2a), else 0
    m=diaglow(D0+pk[...,None,None]*(.75*a1**2+2*Q*Q/3)[:,None,None,None]*H[:,None]); y=np.where(A2<Q/3,(1/3-A2/Q)**2,0); w=1+.5*(y-1)/(y+1); m=m*w[...,None]/4; W=np.sqrt((((1/m)**2)*(np.diff(CB)/2)[None,:,None]).sum(1)); v=0
    for i in range(len(e)-1): n=len(e)-1-i; v+=realband(np.full(n,e[i]),np.full(n,e[i+1]),e[i:-1],e[i+1:],w3[i:]*w3[i]*np.where(np.arange(n)==0,1.,2.),W[i][None,:],W[i:],2*Q*Q/3)
    return sqrt(v)
def run(q,tol=.003,R=26.,Jc=13,Js=21,nx=14,fa=.5,tau=.004,taun=.01,sgn=1.,g=1.,wmax=2.2,gbmax=2.5,batch=2):
    t0=time.time(); mem=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e9 if sys.platform=='darwin' else 1e6)
    def say(*z):
        if mem()>gbmax: sys.exit('memory limit %.2f GB'%mem())
        print(*z,'| t %.0f GB %.2f'%(time.time()-t0,mem()),flush=True)
    E,br,R,Wm,Wr,ps,r,wr,cell,e1a,e1b=setup(q,R,g,wmax,tol); sq=r*np.sqrt(wr); e2=sqrt(2)*cutoff_err(q,R,br,Wr,E); e3,et=angle_err(r,cell,sq,Wm,E,Js,nx); say('q',q,'cells',len(br)-1,'nodes',len(r),ps,'interpolation %.2e %.2e cutoff %.2e angle %.1e %.1e'%(e1a,e1b,e2,e3,et))
    wm=np.sqrt(Wm[cell])*sq[:,None]; V={}; SG={}; nu={}; BSa={}; hs=0; js=list(range(1,Js+1,2)); rest=0.
    for i in range(0,len(js),batch):
        BS,X,tot=blocks(r,cell,E,max(js[i:i+batch]),nx,js[i:i+batch])
        for k in list(X):
            b=BS[k]; BSa[k]=b; w=np.array([wm[:,t] for (t,I,l) in b]).ravel(); h=X.pop(k).reshape(len(w),-1); h*=w[:,None]; h*=w[None,:]; hs+=(k[0]+1)*(h*h).sum(); h=-sgn*(h+h.T)/2
            if k[0]>Jc: nu[k]=top(h); continue
            ev,Uu=np.linalg.eigh(h); nu[k]=ev[-1]; n=(ev>tau)|(ev<-taun); SG[k]=np.sign(ev[n]); Vn=Uu[:,n]; m=int(n.sum()); h-=(Vn*ev[n])@Vn.T; h=(h+h.T)/2; rest=max(rest,top(h,8*U*(m+3)**2*abs(ev).max()))
            V[k]=(Vn*np.sqrt(abs(ev[n]))/w[:,None]*np.tile(sq,len(b))[:,None]).reshape(len(b),len(r),-1)/np.sqrt(wr)[None,:,None]
        say('  j',js[i:i+batch],{k:round(float(v),4) for k,v in nu.items() if k[0] in js[i:i+batch]})
    TotW=np.einsum('tuab,at,bu->',tot,wm**2,wm**2); tail=sqrt(max(TotW-hs+et,0)+1e-12*TotW+4*sqrt(TotW)*RND)/sqrt(Js+3); hi=max([v for k,v in nu.items() if k[0]>Jc]+[rest,tail]); say('HS^2 %.4f j<=%d/2 %.4f'%(TotW,Js,hs),'rest of the blocks j<=%d/2 %.4f'%(Jc,rest),'tail %.4f'%tail,'functions',sum(v.shape[2] for v in V.values())); res={}
    for m2 in range(1,Jc+1,2):
        nc=max(max(b[2] for b in BSa[k]) for k in V)+2; res[m2],N=gram(q,br,r,ps,V,SG,BSa,m2,fa,nc); say('  m=%d/2 theta %.4f N %d'%(m2,res[m2],N))
    ee=e1a+e1b+e2+e3+1e-5; th=max(res.values()); tt=th+hi+ee+5e-5; print('RESULT q',repr(float(q)),'bound %.4f'%tt,'= theta %.4f + rest %.4f + errors %.4f'%(th,hi,ee),'raw check %.1e'%CHECK[0],'OK' if tt<1 and CHECK[0]<1e-9 else 'NOT BELOW 1','t %.0f'%(time.time()-t0),flush=True); return tt
if __name__=='__main__':
    kw=dict(z.split('=') for z in sys.argv[2:]); f={k:(float(v) if k in('R','tol','fa','wmax','gbmax','tau','taun','sgn','g') else int(v)) for k,v in kw.items()}
    for q in sys.argv[1].split(','): run(float(q),**f)
