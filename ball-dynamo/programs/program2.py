"""Program 2, matrices and certificates, written with other formulas than program 1: channels of vector spherical harmonics with closed-form
angular integrals, spherical Bessel functions by the recurrence from sin and cos (2600 bits), matrix products and positivity in ball arithmetic (Arb)."""
import os,sys,json,time,math; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from scipy.special import spherical_jn
from flint import arb,arb_mat,ctx
from propose import lyap as lyapsolve     # only proposes H, nothing depends on it
HI,LO=2600,80
EPS=(14,100)          # poloidal factor 0.14 of the flow
def jl_all(lmax,x):
    """j_0..j_lmax at the ball x by upward recurrence at high precision"""
    s,c=x.sin(),x.cos(); a=[s/x,(s/x-c)/x]
    for l in range(1,lmax+1): a.append((2*l+1)/x*a[l]-a[l-1])
    return a
def jz(l,x): return jl_all(max(l,1),x)[l]
def zeros(K,start=None):
    """zeros <=K of j_l for all l, complete by interlacing: one zero of j_l in each gap of j_{l-1}, none below its first zero"""
    prev=[arb.pi()*n for n in range(1,(start or int(K)+8)+1)]; out=[prev]
    while prev[0]<=K:
        l=len(out); cur=[]
        for a,b in zip(prev[:-1],prev[1:]):
            lo,hi=float(a.mid()),float(b.mid()); flo=spherical_jn(l,lo)
            for _ in range(48):
                m=(lo+hi)/2
                if (spherical_jn(l,m)>0)==(flo>0): lo=m
                else: hi=m
            x=arb((lo+hi)/2)
            for _ in range(8):
                v=jl_all(l+1,x); x=(x-v[l]/(l/x*v[l]-v[l+1])).mid()
            e=(x*arb(2)**-2500).mid(); p,q=(x-e).mid(),(x+e).mid(); fp,fq=jz(l,p),jz(l,q)
            assert p>a and q<b and ((fp>0 and fq<0) or (fp<0 and fq>0)); cur.append(p.union(q))
        assert cur and cur[-1]>K,'zero list too short'      # else a zero <=K could be missing
        out.append(cur); prev=cur
    return out
def speed2():
    """upper bound of |u|^2: for fixed r it is a quadratic a(3X-1)^2+bX(1-X), X=cos^2; bounded by coefficients in Bernstein form on pieces"""
    eps=arb(EPS[0])/EPS[1]; best=0.
    for i in range(4000):
        r=arb((2*i+1)/8000.,1/8000.); s,c=(arb.pi()*r).sin(),(arb.pi()*r).cos(); a=9*eps*eps*s*s; b=9*((eps*(2*s+arb.pi()*r*c))**2+(r*s)**2)
        p0,p1,p2=a,b-6*a,9*a-b
        for j in range(8):
            t0,t1=arb(j)/8,arb(j+1)/8; q=lambda t:p0+p1*t+p2*t*t
            B1=q(t0)+(p1+2*p2*t0)*(t1-t0)/2; best=max(best,*(float(v.upper()) for v in (q(t0),B1,q(t1))))
    return best*(1+1e-12)
BS=620
def bmm(P,Q):
    """product of two matrices given as (midpoint, radius or None), blockwise in ball arithmetic; returns (midpoint, radius)"""
    def cv(R,i0,i1,j0,j1):
        c=R[0][i0:i1,j0:j1].tolist()
        return arb_mat(c) if R[1] is None else arb_mat([[arb(a,e) for a,e in zip(x,y)] for x,y in zip(c,R[1][i0:i1,j0:j1].tolist())])
    n,k,m=P[0].shape[0],P[0].shape[1],Q[0].shape[1]; C=np.zeros((n,m)); E=np.zeros((n,m))
    for q in range(0,k,BS):
        for j in range(0,m,BS):
            B=cv(Q,q,min(q+BS,k),j,min(j+BS,m))
            for i in range(0,n,BS):
                T=(cv(P,i,min(i+BS,n),q,min(q+BS,k))*B).table(); sl=(slice(i,min(i+BS,n)),slice(j,min(j+BS,m)))
                c=np.array([[float(x.mid()) for x in r] for r in T]); e=np.array([[float(x.rad()) for x in r] for r in T]); del T
                C[sl]+=c; E[sl]+=e*1.0000001+2.0**-51*(np.abs(c)+np.abs(C[sl]))
    return C,E*1.0000001
class M2:
    def __init__(s,m,K,Z):
        t0=time.time(); s.m,s.K=m,K; ctx.prec=HI; nr=int(K)+70; eps=arb(EPS[0])/EPS[1]
        G=[arb.legendre_p_root(nr,i,weight=True) for i in range(nr)]; r=[(1+g)/2 for g,_ in G]; w=[g/2 for _,g in G]
        sn=[(arb.pi()*x).sin() for x in r]; cs=[(arb.pi()*x).cos() for x in r]
        a=[6*eps*v for v in sn]; b=[eps*(2*v+arb.pi()*x*c) for v,c,x in zip(sn,cs,r)]; d=[-x*v for v,x in zip(sn,r)]
        L=max(l for l in range(len(Z)) if Z[l][0]<=K)+1; s.src=[]; pos=0; ks=[]; nmax=0.
        for l in range(max(m,1),L+1):
            ll=l*(l+1)
            for typ in ('t','p'):
                q=l if typ=='t' else l-1
                if q>=len(Z): continue
                z=[k for k in Z[q] if k<=K]; assert all(k<=K or k>K for k in Z[q])
                if not z: continue
                T=[];Rr=[];Rh=[]           # rows: nodes; T = toroidal function, (Rr,Rh) = poloidal components of the partner
                cols=[]
                for k in z:
                    jk=jl_all(l+1,k); n=(2/(ll*(jk[l+1]**2 if typ=='t' else jk[l]**2))).sqrt()/(1 if typ=='t' else k); nmax=max(nmax,float(n.upper()))
                    col=[]
                    for x in r:
                        v=jl_all(l+1,k*x); j=v[l]; dj=k*(l/(k*x)*j-v[l+1]); col.append((n*(1 if typ=='t' else k*k)*j,n*ll*j/x,n*(j/x+dj)))
                    cols.append(col)
                mk=lambda c:[[cols[q][i][c] for q in range(len(z))] for i in range(nr)]
                s.src.append((typ,l,pos,len(z),mk(0),mk(1),mk(2))); ks+=z; pos+=len(z)
        s.N=pos; ctx.prec=LO; s.kf=np.array([float(k.mid()) for k in ks]); s.k2=[k*k for k in ks]
        wr=[x*x*v for x,v in zip(r,w)]
        cl=lambda l:(arb(l*l-m*m)/(4*l*l-1)).sqrt() if l>m else arb(0)
        X=lambda p,q:cl(max(p,q)); 
        def A(p,q):
            if p==q: return (3*(cl(p)**2+cl(p+1)**2)-1)/2
            o=min(p,q); return 3*cl(o+1)*cl(o+2)/2
        mat=lambda t:arb_mat(t)
        def scale(f,t): return [[f[i]*x for x in t[i]] for i in range(nr)]
        def comb(*terms):  # sum coef*f(r)*table
            out=None
            for co,f,t in terms:
                q=[[co*f[i]*x for x in t[i]] for i in range(nr)]
                out=q if out is None else [[x+y for x,y in zip(p1,p2)] for p1,p2 in zip(out,q)]
            return out
        nul=lambda n:[[arb(0)]*n for _ in range(nr)]
        def channel(kind,l,lp,sg,T,Rr,Rh):
            """(f_r,f_S,f_T) of u x field in channel lp; kind 'pol' uses (Rr,Rh), kind 'tor' uses T"""
            dl=l-lp; n=len(Rr[0]); ll=l*(l+1); lq=lp*(lp+1); f=nul(n),nul(n),nul(n)
            if dl%2==0:
                Aa=A(l,lp); sgn=sg*(-1)**(dl//2); I1=(ll+lq-6)*Aa/2; I3=(6+ll-lq)*Aa/2; I3p=(6+lq-ll)*Aa/2
                if kind=='pol': f=(comb((-sgn*I3,d,Rh)), comb((sgn*I3p/lq,d,Rr)) if lq else nul(n), comb((-sgn*I1/lq,a,Rh),(sgn*I3p/lq,b,Rr)) if lq else nul(n))
                else: f=(comb((sgn*I3,b,T)), comb((-sgn*I1/lq,a,T)) if lq else nul(n), nul(n))
            else:
                Xx=X(l,lp); de=sg*dl; I2=3*m*Xx; I4=-3*m*Xx
                if kind=='pol': f=(comb((-de*I4,b,Rh)), comb((de*I2/lq,a,Rh),(-de*I4/lq,b,Rr)) if lq else nul(n), comb((de*I4/lq,d,Rr)) if lq else nul(n))
                else: f=(comb((-de*I4,d,T)), nul(n), comb((-de*I2/lq,a,T)) if lq else nul(n))
            return f
        mid=lambda:(np.zeros((s.N,s.N)),np.zeros((s.N,s.N)))
        s.W=mid(); G1=mid(); G2=mid(); s.quad(nr,nmax); eq=arb(0,1e-20)
        def add(P,B,rows,cols):
            t=B.table(); c=np.array([[float(x.mid()) for x in q] for q in t]); e=np.array([[float(x.rad()) for x in q] for q in t])
            P[0][np.ix_(rows,cols)]+=c; P[1][np.ix_(rows,cols)]+=e*1.0000001+np.abs(c)*2.0**-52+1e-20; P[1][np.ix_(rows,cols)]+=np.abs(P[0][np.ix_(rows,cols)])*2.0**-52
        J0=int(K/2)+10
        for lp in range(m,L+3):
            lq=lp*(lp+1); near=[q for q in s.src if abs(q[1]-lp)<=2]
            if not near: continue
            cols=np.concatenate([np.arange(q[2],q[2]+q[3]) for q in near])
            hs=lambda blocks:mat([sum((bk[i] for bk in blocks),[]) for i in range(nr)])
            F=[channel('pol' if q[0]=='p' else 'tor',q[1],lp,1,q[4],q[5],q[6]) for q in near]           # u x e_b
            C=[channel('tor' if q[0]=='p' else 'pol',q[1],lp,-1,q[4],q[5],q[6]) for q in near]          # u x curl e_b
            Dw=lambda t:[[wr[i]*x for x in t[i]] for i in range(nr)]
            Fm=[hs([f[c] for f in F]) for c in range(3)]; Cm=[hs([f[c] for f in C]) for c in range(3)]
            wm=lambda M:mat(Dw(M.table()))
            for q in s.src:            # rows of W from this channel
                if q[1]!=lp: continue
                rows=np.arange(q[2],q[2]+q[3])
                if q[0]=='t': B=(mat(Dw(q[5])).transpose()*Fm[0]+mat(Dw(q[6])).transpose()*Fm[1]*lq)*(-1)
                else: B=mat(Dw(q[4])).transpose()*Fm[2]*lq
                add(s.W,B,rows,cols)
            J=max(3,min(J0,(int(K)+24-lp)//2)); js=range(0 if lp else 1,J)
            ph=[];dph=[]
            for x in r:
                z=2*x*x-1; be=lp; P=[arb(1),arb(be+2)*z/2-arb(be)/2]; dP=[arb(0),arb(be+2)/2]      # Jacobi P_n^(0,lp), derivative by differentiating the recurrence
                for n in range(2,J):
                    c=2*n+be; den=arb(2*n*(n+be)*(c-2)); p1=(c-1)*c*(c-2)/den; p0=-arb((c-1)*be*be)/den; p2=arb(2*(n-1)*(n+be-1)*c)/den
                    P.append((p1*z+p0)*P[n-1]-p2*P[n-2]); dP.append(p1*P[n-1]+(p1*z+p0)*dP[n-1]-p2*dP[n-2])
                x1=x**(lp-1); no=[arb(4*n+2*lp+2).sqrt() for n in range(J)]
                ph.append([no[n]*x1*P[n] for n in js]); dph.append([no[n]*x1*(lp*P[n]+4*x*x*dP[n]) for n in js])
            ph,dph=mat(ph),mat(dph); wph,wdph=wm(ph).transpose(),wm(dph).transpose(); S0=wdph*dph+wph*ph*lq
            for MM,GG,ext in ((Fm,G1,0),(Cm,G2,1)):
                gram=wm(MM[0]).transpose()*MM[0]+(wm(MM[1]).transpose()*MM[1]+wm(MM[2]).transpose()*MM[2])*lq
                if lp+2*(J-1)<=int(K)+24:
                    S=S0
                    if ext and lp: S=S0+arb_mat([[(lp+1)*(arb((4*p+2*lp+2)*(4*q+2*lp+2)).sqrt()) for q in js] for p in js])
                    V=wdph*MM[0]+wph*MM[1]*lq; Sf=np.array([[float(x.mid()) for x in q] for q in S.table()]); Vf=np.array([[float(x.mid()) for x in q] for q in V.table()])
                    di=1/np.sqrt(np.diag(Sf)); Cc=di[:,None]*np.linalg.solve(Sf*np.outer(di,di)+1e-13*np.eye(len(di)),di[:,None]*Vf); Cf=arb_mat(Cc.tolist())
                    X1=Cf.transpose()*V; gram=gram-X1-X1.transpose()+Cf.transpose()*(S*Cf)+arb_mat([[arb(0,1e-14)]*len(cols)]*len(cols))   # quadrature error of V times |C|: see quad
                add(GG,gram,cols,cols)
        # subtract the resolved part
        iD=np.array([float((1/x).mid()) for x in s.k2])[:,None]; WD=(s.W[0]*iD,(s.W[1]*iD+np.abs(s.W[0]*iD)*2.0**-50)*1.0000001)
        T=lambda P:(P[0].T,P[1].T); R1=bmm(T(s.W),WD); R2=bmm(s.W,T(s.W))
        s.Ga=(G1[0]-R1[0],(G1[1]+R1[1])*1.0000001+1e-15*np.abs(G1[0])); s.Gb=(G2[0]-R2[0],(G2[1]+R2[1])*1.0000001+1e-15*np.abs(G2[0]))
        s.src=None; print('prog2 m',m,'K',K,'N',s.N,'err W %.1e Ga %.1e Gb %.1e'%(s.W[1].max(),s.Ga[1].max(),s.Gb[1].max()),'lq %.0f'%s.lq,round(time.time()-t0,1),'s',flush=True)
    def quad(s,nr,nmax):
        K=s.K; best=0; X=2*math.log(4*nmax*(K+1)**3)+math.log(1e12)
        for i in range(8,60):
            rho=i/4; be=(rho-1/rho)/4; al=(1+(rho+1/rho)/2)/2; g=2*math.log(al+1)-2*nr*math.log(rho)
            best=min(best,max(X+g+(2*K+2*math.pi)*be,X+g+math.log(1e9)+(K+math.pi)*be+(K+24)*math.log(rho)))
        s.lq=(best+math.log(10))/math.log(10); assert s.lq<-30
class Form:
    def __init__(s,M,H,U):
        s.M,s.U,s.Hf=M,U,H; s.HW=bmm((H,None),M.W); s.S2=bmm(bmm((H,None),M.Gb),(H,None))
    def neg(s,R,g):
        M=s.M; aR=abs(complex(R))*(1+1e-15); t=1-aR*s.U/M.K-max(-g,0.)/M.K**2-1e-13
        if t<=0: return False
        p=aR*aR/(2*t)*(1+1e-13); re,im=float(np.real(R)),float(np.imag(R)); k=M.kf**2+g; N=M.N; sc=1/np.sqrt(2*M.kf**2); dd=np.outer(sc,sc); q=p*2/M.K**2
        KK=k[:,None]+k[None,:]
        c=s.Hf*KK-re*(s.HW[0]+s.HW[0].T)-2*p*M.Ga[0]-q*(s.S2[0]+s.S2[0].T)/2
        e=np.abs(s.Hf)*(np.abs(KK)+2*abs(g))*2.0**-48+abs(re)*(s.HW[1]+s.HW[1].T)+2.02*p*M.Ga[1]+1.01*q*s.S2[1]+1.01*q*s.S2[1].T+2.0**-48*(abs(re)*(np.abs(s.HW[0])+np.abs(s.HW[0].T))+2*p*np.abs(M.Ga[0])+q*(np.abs(s.S2[0])+np.abs(s.S2[0].T)))
        c=c*dd; e=(e*dd)*1.0000001+np.abs(c)*2.0**-50
        if im!=0:
            y=-im*(s.HW[0]-s.HW[0].T)*dd; f=(abs(im)*(s.HW[1]+s.HW[1].T)+2.0**-48*abs(im)*(np.abs(s.HW[0])+np.abs(s.HW[0].T)))*dd*1.01
            c=np.block([[c,-y],[y,c]]); e=np.block([[e,f],[f,e]])
        c=(c+c.T)/2; e=(e+e.T)/2+np.abs(c)*2.0**-51
        return pd(c,e)
    def inertia(s):
        H=s.Hf; Z=np.zeros_like(H)
        if pd(H,Z): return 0
        e,V=np.linalg.eigh(H); x=V[:,0]; q=x@(H@x); er=4*(len(x)+4)*2.0**-53*(np.abs(x)@(np.abs(H)@np.abs(x)))
        if not q+er<0: return None
        T=float(1-e[0])*np.outer(x,x); T=(T+T.T)/2; P=H+T; return 1 if pd(P,2.0**-49*(np.abs(H)+np.abs(T))) else None
def pd(c,e):
    """is every symmetric matrix within e of c positive definite? X c X^T close to 1 with X an approximate inverse Cholesky factor, in ball arithmetic"""
    from scipy.linalg import cholesky,solve_triangular
    try: L=cholesky(c,lower=True)
    except np.linalg.LinAlgError: return False
    X=np.tril(solve_triangular(L,np.eye(len(c)),lower=True)); 
    if not (np.diag(X)>0).all(): return False
    en=float(e.sum(axis=1).max())*1.0001; xn=float((np.abs(X).sum(axis=1)).max()*np.abs(X).sum(axis=0).max())*1.0001     # |X|_2^2 <= |X|_1 |X|_inf
    E=bmm((X,None),bmm((c,None),(X.T.copy(),None))); D=np.abs(E[0]-np.eye(len(c)))+E[1]
    return bool(float(D.sum(axis=1).max())*1.0001+en*xn<1)
