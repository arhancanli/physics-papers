"""Program 1, matrices and certificates: tables in ball arithmetic (Arb), matrix algebra in double precision with a-priori error bounds.
Notation as in the paper: W, Ga, Gb (Section 4), Box.F builds the matrix (4.2) of the paper, Box.neg proves that it is negative definite."""
import os,sys,time,math; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from flint import arb,ctx
from scipy.linalg import cho_factor,cho_solve,cholesky
from propose import lyap as lyapsolve
ctx.prec=256
u=2.0**-53; TAB=2.0**-50; CERR=2.0**-43
pi=arb.pi(); EPS=arb(7)/50
def dbl(M):
    """arb table -> doubles, checked: |true-double| <= TAB*(|double|+2^-60)"""
    a=np.array([[float(x.mid()) for x in row] for row in M]); 
    for i,row in enumerate(M):
        for j,x in enumerate(row):
            if not (abs(x-arb(a[i,j]))<TAB*(abs(a[i,j])+2.0**-60)): raise ArithmeticError('table precision %d %d %s'%(i,j,x))
    return a
def sj(l,z): return (pi/(2*z)).sqrt()*z.bessel_j(arb(2*l+1)/2) if l>=0 else z.cos()/z
class Zeros:
    """Complete lists of positive zeros. j_0: n pi. The positive zeros of j_{l-1} and j_l interlace (first one: j_{l-1}), so each gap
    between consecutive zeros of j_{l-1} holds exactly one zero of j_l, and there is none below the first zero of j_{l-1}."""
    def __init__(s,K,start=None):
        s.K=K; s.z=[[pi*n for n in range(1,(start or int(K)+8)+1)]]      # each degree loses one zero of the list; about K-8 degrees are needed
        while True:
            l=len(s.z); p=s.z[-1]
            if s.z[-1][0]>K: break
            q=[s.root(l,a,b) for a,b in zip(p[:-1],p[1:])]
            if not (q and q[-1]>K): raise ArithmeticError('zero list too short')      # else a zero <=K could be missing
            s.z.append(q)
    def root(s,l,a,b):
        lo,hi=a.mid(),b.mid(); fa=sj(l,lo)>0
        for _ in range(14):
            m=((lo+hi)/2).mid()
            if (sj(l,m)>0)==fa: lo=m
            else: hi=m
        x=((lo+hi)/2).mid()
        for _ in range(8): x=(x-sj(l,x)/(arb(l)/x*sj(l,x)-sj(l+1,x))).mid()
        e=(arb(2)**-200*x).mid(); lo,hi=(x-e).mid(),(x+e).mid(); f1,f2=sj(l,lo),sj(l,hi)
        if not (((f1>0 and f2<0) or (f1<0 and f2>0)) and lo>a and hi<b): raise ArithmeticError('zero not isolated')
        return lo.union(hi)
def gauss(n):
    N=[arb.legendre_p_root(n,i,weight=True) for i in range(n)]; return [a for a,_ in N],[b for _,b in N]
def angular(m,L,xs):
    """arb tables Y,D,Q (normalised over the full sphere) by the stable three-term recurrence"""
    Y,D,Q={},{},{}; st=[(1-x*x).sqrt() for x in xs]
    def cc(l): return (arb((2*l+1)*(l*l-m*m))/(2*l-1)).sqrt()
    c=arb(1)/(4*pi)
    for i in range(1,m+1): c=c*(2*i+1)/(2*i)
    c=c.sqrt()*(-1)**m; P={m:[c*t**m for t in st]}; P[m-1]=[arb(0)]*len(xs)
    for l in range(m+1,L+1):
        a=(arb(4*l*l-1)/(l*l-m*m)).sqrt(); b=(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt() if l-1>m or l-1==m else arb(0)
        P[l]=[a*(x*p-b*q) for x,p,q in zip(xs,P[l-1],P[l-2])]
    for l in range(m,L+1):
        k=cc(l) if l>m else arb(0)
        Y[l]=P[l]; Q[l]=[m*p/t for p,t in zip(P[l],st)]
        D[l]=[(l*x*p-k*q)/t for x,p,q,t in zip(xs,P[l],P[l-1],st)] if l>0 else [arb(0)]*len(xs)
    f=lambda T:{l:dbl([v])[0] for l,v in T.items()}
    return f(Y),f(D),f(Q)
def umax2():
    """rigorous upper bound for |u|^2 on the closed ball"""
    best=arb(0); n=500; nx=100
    for i in range(n):
        r=(arb(i)/n).union(arb(i+1)/n); s,c=(pi*r).sin(),(pi*r).cos(); a=9*EPS**2*s*s; b=9*(EPS**2*(2*s+pi*r*c)**2+r*r*s*s)
        for j in range(nx):
            X=(arb(j)/nx).union(arb(j+1)/nx); xm=(arb(2*j+1)/(2*nx)); 
            # mean value form in X
            f0=a*(3*xm-1)**2+b*xm*(1-xm); df=6*a*(3*X-1)+b*(1-2*X); v=f0+df*(X-xm)
            if v.upper()>best: best=v.upper()
    return best
def parity(A):
    """every angular function here is exactly even or odd in x=cos(theta); the nodes are symmetric; decide which"""
    e,o=np.abs(A-A[::-1]).max(),np.abs(A+A[::-1]).max()
    if min(e,o)>1e-9*max(e,o): raise ArithmeticError('parity')
    return 1 if e<o else -1
class Mode:
    """matrices for one azimuthal number m: W, Ga, Gb with entrywise error bounds eW, eGa, eGb"""
    def __init__(s,m,K,Z=None,verbose=False):
        t0=time.time(); s.m,s.K=m,K; Z=Z or Zeros(K); nr=int(K)+62
        L=max(l for l in range(len(Z.z)) if Z.z[l][0]<=K)+1; nt=L+10
        rs,ws=gauss(nr); rs=[(1+x)/2 for x in rs]; ws=[w/2 for w in ws]; xs,wt=gauss(nt)
        s.wr=dbl([[w*r*r for r,w in zip(rs,ws)]])[0]; s.wt=dbl([[2*pi*w for w in wt]])[0]
        sn=[(pi*r).sin() for r in rs]; cs=[(pi*r).cos() for r in rs]; st=[(1-x*x).sqrt() for x in xs]
        ur=dbl([[6*EPS*a for a in sn],[EPS*(2*a+pi*r*b) for a,b,r in zip(sn,cs,rs)],[-r*a for a,r in zip(sn,rs)]])
        P2=dbl([[(3*x*x-1)/2 for x in xs],[-3*x*t for x,t in zip(xs,st)]])
        s.flow=[(0,ur[0],P2[0]),(1,ur[1],P2[1]),(2,ur[2],P2[1])]
        Y,D,Q=angular(m,L+2,xs); s.blocks=[];s.B=[];s.C=[]; ks=[]; pos=0; nmax=0.
        for l in range(max(m,1),L+1):
            ll=l*(l+1)
            for typ in (0,1):
                if l-typ>=len(Z.z): continue
                z=[k for k in Z.z[l-typ] if k<=K]; 
                if any(not(k<=K or k>K) for k in Z.z[l-typ]): raise ArithmeticError('zero at the cut-off')
                if not z: continue
                J=[[None]*len(z) for _ in rs]; Vr=[r[:] for r in J]; H=[r[:] for r in J]
                for b,k in enumerate(z):
                    n=1/(sj(l+1,k)**2*ll/2).sqrt() if typ==0 else 1/(k*(sj(l,k)**2*ll/2).sqrt()); nmax=max(nmax,float(n.upper()))
                    q=n if typ==0 else n*k*k     # factor of the toroidal function: B for typ 0, C for typ 1
                    for i,r in enumerate(rs):
                        x=k*r; jm,j0=sj(l-1,x),sj(l,x); jp=(2*l+1)/x*j0-jm if x>l else sj(l+1,x)
                        v=k*(jm+jp)/(2*l+1); dj=k*(l*jm-(l+1)*jp)/(2*l+1)
                        J[i][b]=q*j0; Vr[i][b]=n*ll*v; H[i][b]=n*(v+dj)
                J,Vr,H=dbl(J),dbl(Vr),dbl(H); ph=1j**l
                tor=[(1,1j*ph,Q[l],J),(2,-ph,D[l],J)]; pol=[(0,ph,Y[l],Vr),(1,ph,D[l],H),(2,1j*ph,Q[l],H)]
                s.blocks.append((typ,l,slice(pos,pos+len(z)))); s.B.append(tor if typ==0 else pol); s.C.append(pol if typ==0 else tor); ks+=z; pos+=len(z)
        s.N=pos; s.k=dbl([ks])[0]; s.k2=dbl([[k*k for k in ks]])[0]; s.Y,s.D,s.Q=Y,D,Q; s.rs,s.L=rs,L
        s.quad(nr,nmax)
        uB=[s.cross(F) for F in s.B]; uC=[s.cross(F) for F in s.C]
        W,eW=s.mat(s.C,uB,3); G1,e1=s.mat(uB,uB,6); G2,e2=s.mat(uC,uC,6)
        s.W,s.eW=W,eW; aW=np.abs(W); Di=1/s.k2; g=(s.N+20)*u
        s.Ga=G1-W.T@(W*Di[:,None]); s.eGa=e1+g*(aW.T@(aW*Di[:,None]))*1.01+1.01*(eW.T@(aW*Di[:,None])+aW.T@(eW*Di[:,None])+eW.T@(eW*Di[:,None]))+4*u*np.abs(G1)
        del G1,e1; s.Gb=G2-W@W.T; s.eGb=e2+1.01*g*(aW@aW.T)+1.01*(eW@aW.T+aW@eW.T+eW@eW.T)+4*u*np.abs(G2); del G2,e2,aW
        for UU,ext,nm in ((uB,0,'a'),(uC,1,'b')): s.reduce(UU,ext,nm)
        for nm in ('Ga','Gb'): M=getattr(s,nm); setattr(s,nm,(M+M.T)/2)     # exact symmetrisation of doubles up to 1 ulp
        s.eGa=(s.eGa+s.eGa.T)/2+2*u*np.abs(s.Ga); s.eGb=(s.eGb+s.eGb.T)/2+2*u*np.abs(s.Gb)
        del uB,uC; s.B=s.C=None
        if verbose: print('m',m,'K',K,'N',s.N,'nr',nr,'nt',nt,'max err W %.1e Ga %.1e Gb/k2 %.1e'%(eW.max(),s.eGa.max(),(s.eGb/np.outer(s.k,s.k)).max()),'log10 quadrature error %.0f'%s.lq,round(time.time()-t0,1),'s',flush=True)
    def quad(s,nr,nmax):
        """Gauss-Legendre error for all radial integrals: |f|<=M on the ellipse, error <= (64/15)M rho^(-2n)/(1-rho^-2)/2 ; polynomials of degree d<=K+24 enter with rho^d"""
        K=s.K; best=0; X=math.log(nmax*(K+1)**3*4)*2+math.log(1e12)   # fields and curls: <= n(l+1)^2 k^2-type factors, flow <= 100 per factor
        for rho in np.arange(2,14,.25):
            be=(rho-1/rho)/4; al=(1+(rho+1/rho)/2)/2
            a=X+2*math.log(al+1)+(2*K+2*math.pi)*be-2*nr*math.log(rho)
            b=X+math.log(1e9)+2*math.log(al+1)+(K+math.pi)*be+(K+24)*math.log(rho)-2*nr*math.log(rho)
            best=min(best,max(a,b))
        s.lq=(best+math.log(10))/math.log(10); 
        if s.lq>-24: raise ArithmeticError('quadrature')
        s.eq=1e-20
    def cross(s,F):
        out=[]
        for (uc,ur,ua) in s.flow:
            for (fc,p,A,R) in F:
                if uc==fc: continue
                out.append((3-uc-fc,p if (uc,fc) in ((0,1),(1,2),(2,0)) else -p,ua*A,ur[:,None]*R))
        return out
    def ip(s,F,G):
        M=0.;E=0.
        for (c1,p1,A1,R1) in F:
            aw=(np.abs(R1)*s.wr[:,None]).T; rw=(R1*s.wr[:,None]).T
            for (c2,p2,A2,R2) in G:
                if c1!=c2: continue
                p=np.conj(p1)*p2
                AA=A1*A2
                if not AA.any(): continue
                if parity(A1)*parity(A2)<0: continue      # odd in cos(theta): the integral is exactly zero
                if p.imag!=0: raise ArithmeticError('not real')
                a=float(np.dot(s.wt,AA)); aa=float(np.dot(s.wt,np.abs(AA)))
                M=M+p.real*a*(rw@R2); E=E+aa*(aw@np.abs(R2))
        return M,E
    def mat(s,Lf,Rf,dl):
        M=np.zeros((s.N,s.N)); E=np.zeros((s.N,s.N))
        for i,(t1,l1,s1) in enumerate(s.blocks):
            for j,(t2,l2,s2) in enumerate(s.blocks):
                if abs(l1-l2)<=dl:
                    a,e=s.ip(Lf[i],Rf[j]); M[s1,s2]=a; E[s1,s2]=e*CERR+s.eq
        return M,E
    def reduce(s,UU,ext,nm):
        """subtract the gradient part: G -> G - (C^T V + V^T C - C^T S C), valid for every coefficient matrix C"""
        K=s.K; J0=int(K/2)+10; Red=np.zeros((s.N,s.N)); Er=np.zeros((s.N,s.N))
        for l in range(s.m,s.L+3):
            J=max(3,min(J0,int((K+24-l)//2))); js=range(0 if l else 1,J)
            if l+2*(J-1)>K+24: continue
            f=[[None]*len(js) for _ in s.rs]; df=[r[:] for r in f]; fr=[r[:] for r in f]
            al=arb(2*l+1)/2
            for i,r in enumerate(s.rs):
                z=2*r*r-1; P=[arb(1),(al+2)*z/2-al/2]      # Jacobi P^(0,al)
                for n in range(2,J):
                    c=2*n+al; P.append(((c-1)*((c)*(c-2)*z-al*al)*P[n-1]-2*(n-1)*(n+al-1)*c*P[n-2])/(2*n*(n+al)*(c-2)))
                rl=r**(l-1)
                for b,n in enumerate(js):
                    nf=arb(4*n+2*l+3).sqrt()
                    if n==0: dP=arb(0)
                    else:
                        c=2*n+al; dP=(n*(-al-c*z)*P[n]+2*n*(n+al)*P[n-1])/(c*(1-z*z))
                    fr[i][b]=nf*rl*P[n]; df[i][b]=nf*rl*(l*P[n]+4*r*r*dP)
            fr,df=dbl(fr),dbl(df); f1=dbl([[arb(4*n+2*l+3).sqrt() for n in js]])[0]
            w=s.wr[:,None]; e=(ext*(l+1) if l else 0)
            S=(df*w).T@df+l*(l+1)*((fr*w).T@fr)+e*np.outer(f1,f1); aS=(np.abs(df)*w).T@np.abs(df)+l*(l+1)*((np.abs(fr)*w).T@np.abs(fr))+e*np.outer(f1,f1)
            d=1/np.sqrt(np.diag(S)); S=S*np.outer(d,d); aS=aS*np.outer(d,d)*CERR; S=(S+S.T)/2
            ph=1j**l; gr=[(0,ph,s.Y[l],df*d),(1,ph,s.D[l],fr*d),(2,1j*ph,s.Q[l],fr*d)]; ids=[];Vs=[];Es=[]
            for bl,(blk,F) in enumerate(zip(s.blocks,UU)):
                t,l2,s2=blk
                if abs(l2-l)<=2:
                    v,ev=s.ip(gr,F); n=s2.stop-s2.start; ids.append(s2); Vs.append(v*np.ones((len(js),n))); Es.append(ev*CERR*np.ones((len(js),n))+s.eq)
            if not ids: continue
            idx=np.concatenate([np.arange(q.start,q.stop) for q in ids]); V=np.hstack(Vs); eV=np.hstack(Es)
            C=cho_solve(cho_factor(S+1e-13*np.eye(len(js))),V); aC=np.abs(C); T=2*V-S@C; X=C.T@T; X=(X+X.T)/2
            n=(len(js)+12)*u; eT=2*eV+aS@aC+n*(2*np.abs(V)+np.abs(S)@aC)
            eX=1.01*(aC.T@eT+n*aC.T@np.abs(T)); Red[np.ix_(idx,idx)]+=X; Er[np.ix_(idx,idx)]+=(eX+eX.T)/2
        if nm=='a': s.Ga=s.Ga-Red; s.eGa=s.eGa+Er+20*u*np.abs(Red)
        else: s.Gb=s.Gb-Red; s.eGb=s.eGb+Er+20*u*np.abs(Red)
def posdef(A,E,beta=2.0**-10):
    """A symmetric double matrix, E>=0 entrywise error; True proves A+E'>0 for |E'|<=E (Cholesky with shift, Rump / Higham Thm 10.3)"""
    n=len(A); B=A-beta*np.eye(n); tr=float(np.abs(np.diag(A)).sum())
    try: Lc=cholesky(B,lower=True,check_finite=True)
    except np.linalg.LinAlgError: return False
    back=1.01*(n+2)*u*tr*1.01+4*u*(np.abs(np.diag(A)).max()+1); en=float(E.sum(axis=1).max())*1.01
    return bool(back+en<beta)
class Box:
    """one symmetric matrix H; prepares F(R,g)=sym(2H(-D-g+RW))+pre(2Ga+2 H Gb H/K^2)"""
    def __init__(s,M,H,U):
        s.M,s.H,s.U=M,H,U; aH=np.abs(H); n=(M.N+20)*u; s.HW=H@M.W; s.eHW=1.01*(aH@M.eW+n*aH@np.abs(M.W))
        X=H@M.Gb; s.S2=X@H; s.S2=(s.S2+s.S2.T)/2; aX=aH@(np.abs(M.Gb)*(2.2*n)+1.02*M.eGb); s.eS2=1.01*(aX@aH); s.aH=aH
    def F(s,R,g=0.,w=0.):    # R complex allowed: returns real 2N form if needed
        M=s.M; aR=abs(R)*(1+4*u); t=1-aR*s.U/M.K-max(-g,0)/M.K**2-1e-12
        if t<=0: return None
        pre=aR**2/(2*t)*(1+1e-14); k=M.k2+g
        Mr=np.real(R)*(s.HW+s.HW.T)-s.H*(k[:,None]+k[None,:]); E=aR*(s.eHW+s.eHW.T)+2.0**-48*s.aH*(np.abs(k)[:,None]+np.abs(k)[None,:]+2*abs(g))
        G=2*M.Ga+2*s.S2/M.K**2; eG=2*M.eGa+2*s.eS2/M.K**2; F=Mr+pre*G; E=E+1.01*pre*eG+2.0**-49*(np.abs(Mr)+aR*(np.abs(s.HW)+np.abs(s.HW.T))+pre*(2*np.abs(M.Ga)+2*np.abs(s.S2)/M.K**2))
        if np.imag(R)==0: return F,E,None
        return F,E,np.imag(R)*(s.HW-s.HW.T)     # i*Im R (HW-(HW)^T) is the Hermitian imaginary part
    def neg(s,R,g=0.):
        o=s.F(R,g)
        if o is None: return False
        F,E,I=o; d=1/np.sqrt(2*s.M.k2); dd=np.outer(d,d); A=-F*dd; Es=1.001*E*dd+4*u*np.abs(A)
        if I is not None:
            I=-I*dd; e2=Es+4*u*np.abs(I)+2*abs(np.imag(R))*s.eHW*dd+2*abs(np.imag(R))*s.eHW.T*dd; A=np.block([[A,-I],[I,A]]); Es=np.block([[Es,e2],[e2,Es]])
        return posdef(A,Es)
    def inertia(s):
        """0: H>0 ; 1: exactly one negative eigenvalue; None: not decided"""
        H=s.H; n=len(H); Z=np.zeros((n,n)); 
        if posdef(H,Z): return 0
        e,V=np.linalg.eigh(H); x=np.round(V[:,0]*2**20)/2**20
        if not x@(H@x)<-1e-6: return None
        if (2*n+4)*u*(np.abs(x)@(s.aH@np.abs(x)))>1e-7: return None
        P=H+(1.-e[0])*np.outer(x,x); P=(P+P.T)/2; return 1 if posdef(P,8*u*(np.abs(H)+(1.-e[0])*np.abs(np.outer(x,x)))) else None
