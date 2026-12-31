"""Certificate for the tail part A_t of the right inverse, ONE class for all n>=0: transversal number l=n/r in [0,lm], r>=RA (cut-off chi: 0 for r<=r0:=max(RA,n/lm), 1 for r>=r0+1.5; sources g in r>=r0+7, |j|<=M).
A_t=A0+(lam-lam0)A1. A0: W=Op(X0)g+(1/r)Op(Y0)g, Op(B)=sum_c T_c(l(r)) B_c*, symbols on the line Re mu=eta: X0=Chebyshev interpolant in l of R=(A0(mu)-l^2)^-1, Y0=interpolant of -R M, M=T1 X0-2 l d X0'. P W=g+sum_q r^-q Op(E_q)g+rest (r^-5). A1: derivative of X0, Y0 in lam.
Bounds: for each Chebyshev coefficient f(x), x=Im mu, the supremum over the line: uniform nodes, Everett's interpolation formula: |f|<=max|f_k|+sum_q E_2q max|d^2q f_k| (q<=5: .125, .02344, .00489, .00107, .00025)+26390 (g/rho)^12 M0 (12 points) with |d^2q|<=4^(q-1) max|d2|, together .43 max|d2 f_k| (second differences of the computed matrices),
M0>=|f| on the discs of radius rho by products of norms (Neumann's series for R on a covering by boxes, which also shows that there are no poles). |x|>60: chords with second derivatives from products of norms; |x|>2e4: one bound. The commutator uses the line Re mu=sg.
usage: tail3.py SER.npz lm RA eta M nc lam0 [lam0 ...]   (certify(l0): all constants; q2(o,t): bound for the whole disc |lam-l0|<=t)"""
import sys, time, numpy as np
from numpy.polynomial import chebyshev as Ch
A_,B_,E_,JJ,UP=.8,.05,.03,5,1+1e-7
def cheap(X): a=np.abs(X); return np.sqrt(a.sum(-1).max(-1)*a.sum(-2).max(-1))*UP      # >= spectral norm, works on stacks
def spec(X): return np.sqrt(np.maximum(np.linalg.eigvalsh(np.conj(np.swapaxes(X,-1,-2))@X)[...,-1],0))*UP+1e-12
def roll(win,C):                                           # the last three nodes in single precision, in buffers that are used again
    if len(win)<3: return win+[[z.astype(np.complex64) for z in C]]
    old=win[0]
    for x,z in zip(old,C): x[...]=z
    return win[1:]+[old]
class Tail:
    def __init__(s,ser,lm=4.85,RA=29.,eta=.8,M=40,nc=11,rho=.4,sg=1.9,gap=7.,width=1.5,LP=52,omf=1.):
        s.lm,s.RA,s.eta,s.M,s.nc,s.rho,s.sg,s.gap,s.width,s.LP=lm,RA,eta,M,nc,rho,sg,gap,width,LP; om=s.om=float(ser["omega"])*omf; N=int(ser["N"]); a=ser["a"][:,0].real; s.a=a; s.k=a[0]; Mo=M+LP; s.Mo=Mo; L=s.L=2*M+1
        j=s.j=np.arange(-M,M+1); jo=np.arange(-Mo,Mo+1); mq=np.arange(-N,N+1); s.lo=slice(LP,LP+L); g=2048; Kq=1/(1-1j*om*mq); th=lambda c:(np.fft.ifft(np.r_[c[N:],np.zeros(g-len(c)),c[:N]])*g).real; ft=lambda f: np.fft.fft(f)/g
        nQ=ser["Q"].shape[0]; Q=ser["Q"][:,0]; u=[th(Q[i]) for i in range(nQ)]; v=[th(Q[i]*Kq) for i in range(nQ)]; w=[x-y/A_ for x,y in zip(u,v)]; w[0]=w[0]-B_/A_; mul=lambda x,y,P: [sum(x[i]*y[p-i] for i in range(max(0,p-nQ+1),min(p,nQ-1)+1)) for p in range(P)]
        P=2*nQ-1; pad=lambda x: list(x)+[0*x[0]]*(P-nQ); t=[x-y for x,y in zip(pad(u),mul(u,u,P))]; o2=[-2*x for x in u]; o2[0]=o2[0]+1; Fu=[(x+y)/E_ for x,y in zip(mul(o2,w,P),t)]; Fv=[-x/(A_*E_) for x in t]; idx=(jo[:,None]-j[None])%g; s.TU=[ft(f)[idx] for f in Fu[:JJ]]; s.TV=[ft(f)[idx] for f in Fv[:JJ]]
        l1=lambda f: np.abs(ft(f)); fr=np.abs(np.fft.fftfreq(g,1/g)); s.cut=sum(l1(Fu[q])[fr>LP].sum()+1.2*l1(Fv[q])[fr>LP].sum() for q in range(JJ)); s.supu=max(np.abs(Fu[0]).max(),0)*1.0005; s.supv=np.abs(Fv[0]).max()*1.0005    # sup norms: 2048 points, 1.0005 covers the points between (|Q'|/|Q| times pi/2048)
        s.vq=[np.abs(ft(f)).sum() for f in Fv]; s.v1=s.vq[1]
        s.Frem=sum((np.abs(Fu[q]).max()+1.2*np.abs(Fv[q]).max())*1.01*RA**-(q-5.) for q in range(5,P)); s.arem=sum(abs(a[q])*RA**-(q-5.) for q in range(5,len(a)))
        D=np.zeros((2*Mo+1,L)); D[np.arange(LP,LP+L),np.arange(L)]=1; s.D=D; s.ij=1j*j; al=s.al=np.r_[0,a[1:JJ]]; s.al2=[sum(al[i]*al[p-i] for i in range(p+1)) for p in range(JJ)]
        nd=s.nd=nc+3; zc=np.cos(np.pi*(np.arange(nd)+.5)/nd); zn=np.cos(np.pi*(np.arange(nc)+.5)/nc); s.Tn=np.array([[(2-(c==0))/nc*np.cos(c*np.pi*(i+.5)/nc) for i in range(nc)] for c in range(nc)]); s.Td=np.array([[(2-(c==0))/nd*np.cos(c*np.pi*(i+.5)/nd) for i in range(nd)] for c in range(nd)])
        V=lambda z,q: np.array([Ch.chebval(z,Ch.chebder(np.eye(nc)[c],q)*(2/lm)**q if q else np.eye(nc)[c]) for c in range(nc)]); s.Vd=[V(zc,q) for q in range(3)]; s.Vn=[V(zn,q) for q in range(2)]; s.ln,s.ld=lm*(1+zn)/2,lm*(1+zc)/2
        s.La=[np.abs(v.T@s.Tn) for v in s.Vd]; s.Ln1=np.abs(s.Vn[1].T@s.Tn); s.aTd=np.abs(s.Td)
    def setlam(s,l0):
        s.l0=l0; s.K=1/(1+l0-1j*s.om*s.j); s.F=[p+q*s.K for p,q in zip(s.TU,s.TV)]; s.k0=np.abs(s.K).max(); s.f=[float(cheap(x)) if q else min(float(cheap(x)),s.supu+s.supv*s.k0) for q,x in enumerate(s.F)]; s.res=0.
    def base(s,mu):
        d=mu+1j*s.k*s.j; A=np.broadcast_to(s.F[0][s.lo]+np.diag(d*d+1j*s.om*s.j-s.l0),(s.nc,s.L,s.L))-(s.ln**2)[:,None,None]*np.eye(s.L); R=np.linalg.inv(A); s.res=max(s.res,np.abs(A@R-np.eye(s.L)).sum(-1).max()); return d,R
    def jets(s,d,R,g,kmax=.8):
        """crude bounds (value, first, second derivative) of all E_q (weights RA^-q summed) at the nd nodes, on |mu-mu_k|<=g; also of X0, d X0, Y0..; None if Neumann's series does not converge"""
        J=np.abs(s.j)[:,None]; ad=np.abs(d)[:,None]; aR=np.abs(R); c=lambda W: np.sqrt((W*aR).sum(-1).max(-1)*(W*aR).sum(-2).max(-1))*UP; r,dr,Jr,Jdr,J2r,d2r=[c(x) for x in (1.,ad,J,J*ad,J**2*1.,ad**2)]
        ka=2*g*dr+g*g*r; s.rad=np.min((np.sqrt(dr**2+r)-dr)/r)                    # radius of convergence: 2 s dr+s^2 r=1
        if ka.max()>=kmax: return None
        nu=1/(1-ka); return s.compose({"1":r*nu,"d":(dr+g*r)*nu,"J":Jr*nu,"Jd":(Jdr+g*Jr)*nu,"JJ":J2r*nu,"dd":(d2r+2*g*dr+g*g*r)*nu})
    def far(s,x):
        """the same bounds for all |Im mu|>=x (x large): |d_j|>=y=x-kM, |D_j|>=y^2-c for the diagonal entries, all quantities fall with x"""
        y=x-s.k*s.M; c=s.om*s.M+abs(s.l0)+s.lm**2+2*s.sg*s.sg; r=1/(y*y-c-s.f[0]); assert y>1e3 and c<1e-3*y*y; o=np.ones(s.nc); q=1.01*(1+s.f[0]*r); return s.compose({"1":o*r,"d":o*q/y,"J":o*s.M*r,"Jd":o*s.M*q/y,"JJ":o*s.M**2*r,"dd":o*q})
    def compose(s,n0):
        zero=0*n0["1"]; j0={}; Zp={"1":None,"d":("1",1.),"J":None,"Jd":("J",1.),"JJ":None,"dd":("d",2.)}; dd0=n0["d"]; dd1=n0["1"]+2*dd0**2
        for z in ("1","J","JJ","d","Jd","dd"): p=Zp[z]; zr=(j0[p[0]]*p[1]) if p else np.array([zero,zero,zero]); n1=zr[0]+2*n0[z]*dd0; n2=zr[1]+2*n1*dd0+2*n0[z]*dd1; j0[z]=np.array([n0[z],n1,n2])
        pr=lambda x,y: np.array([x[0]*y[0],x[1]*y[0]+x[0]*y[1],x[2]*y[0]+2*x[1]*y[1]+x[0]*y[2]]); al,al2,f,ld,ln,RA=np.abs(s.al),np.abs(s.al2),s.f,s.ld,s.ln,s.RA; dl=np.abs(ln[None]**2-ld[:,None]**2)*s.La[0]; v=1+s.supv*s.k0**2; v1=s.v1*s.k0**2
        def orders(X,Y,ax,ay):                             # ax, ay: low part of the order zero operator applied to X, Y
            T2=lambda H: f[2]*H("1",0)+2*al[2]*H("Jd",0)+al[1]*H("J",0)+(al2[2]+1)*H("JJ",0)+.25*H("1",0); T3=lambda H: f[3]*H("1",0)+2*al[3]*H("Jd",0)+2*al[2]*H("J",0)+al2[3]*H("JJ",0); T4=lambda H: f[4]*H("1",0)+2*al[4]*H("Jd",0)+3*al[3]*H("J",0)+al2[4]*H("JJ",0); S1=lambda z: ld*Y(z,1)+Y(z,0)
            E0=f[0]*X("1",0)+ax; E1=f[1]*X("1",0)+2*al[1]*X("Jd",0)+2*ld*X("J",0)+2*ld*X("d",1)+ay+f[0]*Y("1",0); E2=T2(X)+2*ld*X("1",1)+ld**2*X("1",2)+2*al[1]*ld*X("J",1)+f[1]*Y("1",0)+2*al[1]*Y("Jd",0)+2*ld*Y("J",0)+2*S1("d")
            E3=T3(X)+2*al[2]*ld*X("J",1)+T2(Y)+2*al[1]*S1("J")+2*Y("1",0)+4*ld*Y("1",1)+ld**2*Y("1",2); E4=T4(X)+2*al[3]*ld*X("J",1)+T3(Y)+2*al[2]*S1("J"); return sum(e*RA**-q for q,e in enumerate((E0,E1,E2,E3,E4)))
        ip=lambda b: (lambda z,q: b[z]@s.La[q].T); one=j0["1"]
        Mi=f[1]*one+2*al[1]*j0["Jd"]+2*ln*j0["J"]+2*ln*(j0["d"]@s.Ln1.T); y0={z:pr(j0[z],Mi) for z in j0}; X,Y=ip(j0),ip(y0); s.jX,s.jY=X,Y; t0=orders(X,Y,one@dl.T,Mi@s.La[0].T+y0["1"]@dl.T)
        x1={z:v*pr(j0[z],one) for z in j0}; M1=f[1]*x1["1"]+2*al[1]*x1["Jd"]+2*ln*x1["J"]+2*ln*(x1["d"]@s.Ln1.T)+v1*one; y1={z:pr(x1[z],Mi)+pr(j0[z],M1) for z in j0}; U,W=ip(x1),ip(y1); s.kX,s.kY=U,W
        t1=orders(U,W,v*(one@s.La[0].T+pr(one,one)@dl.T),(v*pr(one,Mi)+M1)@s.La[0].T+y1["1"]@dl.T)+v*(X("1",0)+Y("1",0)/RA)+v1*X("1",0)/RA; k0=s.k0
        return t0,t1,v*(U("1",0)+W("1",0)/RA)+v1*U("1",0)/RA+s.supv*k0**3*(X("1",0)+Y("1",0)/RA)+s.v1*k0**3*X("1",0)/RA,s.supv*k0**3*(U("1",0)+k0*X("1",0))
    def symbols(s,d,R,full=True):
        """0: the operator A_t(l0), 1: its derivative in lam (first-order corrector). Returns the lists of error symbols e0 (5 orders), e1 (5), e2 (2), e3 (1) of (P(l0+s))(A0+s A1)-1 = e0+s e1+s^2 e2+s^3 e3+.. and (X0,X0',Y0,Y0') of both"""
        F,TV,D,ij,al,al2,lo,emb,K=s.F,s.TV,s.D,s.ij,s.al,s.al2,s.lo,s.emb,s.K; c=lambda v: v[:,None]; dd=c(d); ev=lambda b,V: np.einsum("ci,cab->iab",V,b); ln=s.ln[:,None,None]; l=s.ld[:,None,None]; ip=lambda Z: np.einsum("ci,iab->cab",s.Tn,Z)
        T1=lambda X,l: F[1]@X+emb(c(2*al[1]*ij*d)*X+(2j*l)*c(ij)*X); b0=ip(R); M=T1(R,ln)[:,lo]-2*ln*dd*ev(b0,s.Vn[1]); b1=ip(-R@M); V=np.eye(s.L)+TV[0][lo]*K**2; R1=R@V@R; c0=ip(R1); M1=T1(R1,ln)[:,lo]-2*ln*dd*ev(c0,s.Vn[1])-(TV[1][lo]*K**2)@R; c1=ip(-R1@M-R@M1)
        P0=[ev(b0,V_) for V_ in s.Vd]+[ev(b1,V_) for V_ in s.Vd]; P1=[ev(c0,V_) for V_ in s.Vd]+[ev(c1,V_) for V_ in s.Vd]; aux=((P0[0],P0[1],P0[3],P0[4]),(P1[0],P1[1],P1[3],P1[4]))
        if not full: return aux
        dA=c(d*d+1j*s.om*s.j-s.l0); Aop=lambda X: F[0]@X+emb((dA-l*l)*X); t2,t3,t4=c(2*al[2]*ij*d-al[1]*ij-al2[2]*s.j**2+.25-s.j**2),c(2*al[3]*ij*d-2*al[2]*ij-al2[3]*s.j**2),c(2*al[4]*ij*d-3*al[3]*ij-al2[4]*s.j**2); a_=lambda q: c(2*al[q]*ij)
        def apply(X0,X1,X2,Y0,Y1,Y2):
            S0=-l*X1; S1=-l*Y1-Y0; return [Aop(X0),T1(X0,l)+emb(-2*l*dd*X1)+Aop(Y0),F[2]@X0+emb(t2*X0+2*l*X1+l*l*X2+a_(1)*S0+2*dd*S1)+T1(Y0,l),F[3]@X0+F[2]@Y0+emb(t3*X0+a_(2)*S0+a_(1)*S1+2*Y0+4*l*Y1+l*l*Y2+t2*Y0),F[4]@X0+F[3]@Y0+emb(t4*X0+a_(3)*S0+a_(2)*S1+t3*Y0)]
        dP=lambda X,Y: (-emb(X)-(TV[0]*K**2)@X,-emb(Y)-(TV[0]*K**2)@Y-(TV[1]*K**2)@X); X0,Y0,U0,W0=P0[0],P0[3],P1[0],P1[3]; e0=apply(*P0); e0[0]=e0[0]-D; e1=apply(*P1); q=dP(X0,Y0); e1[0]=e1[0]+q[0]; e1[1]=e1[1]+q[1]; q=dP(U0,W0); K3=K**3
        return e0,e1,[q[0]+(TV[0]*K3)@X0,q[1]+(TV[0]*K3)@Y0+(TV[1]*K3)@X0],[(TV[0]*K3)@U0-(TV[0]*K3*K)@X0],aux
    def maps(s):
        """Chebyshev coefficients (degree<nd) of m(l) d^q/dl^q of a series of degree<nc, as matrices nd x nc: keys (power of l, q)"""
        x=np.cos(np.pi*(np.arange(s.nd)+.5)/s.nd); l=s.lm*(1+x)/2; s.Pi={}
        for q in range(3):
            for a in range(4): s.Pi[a,q]=s.Td@((l**a)[:,None]*s.Vd[q].T)
    def coefs(s,d,R,full=True):
        """the same matrices as symbols(), directly as coefficients in l (products F_q B only once for each coefficient): lists e0,e1,e2,e3 and the auxiliary ones"""
        if not hasattr(s,"Pi"): s.maps()
        F,TV,ij,al,al2,lo,K=s.F,s.TV,s.ij,s.al,s.al2,s.lo,s.K; L,nc,nd=s.L,s.nc,s.nd; c=lambda v: v[:,None]; dd=c(d); ln=s.ln[:,None,None]; ip=lambda Z: np.tensordot(s.Tn,Z,(1,0)); Pm=lambda a,q,Z: np.tensordot(s.Pi[a,q],Z,(1,0))
        big=lambda G,Z: (G@Z.transpose(1,0,2).reshape(L,-1)).reshape(G.shape[0],Z.shape[0],L).transpose(1,0,2)                  # one product for all coefficients
        def T1lo(X): return big(F[1][lo],X)+c(2*al[1]*ij*d)*X+(2j*ln)*c(ij)*X
        ev1=lambda b: np.tensordot(s.Vn[1].T,b,(1,0)); b0=ip(R); M=T1lo(R)-2*ln*dd*ev1(b0); b1=ip(-R@M); V=np.eye(L)+TV[0][lo]*K**2; R1=R@V@R; c0=ip(R1); M1=T1lo(R1)-2*ln*dd*ev1(c0)-big(TV[1][lo]*K**2,R); c1=ip(-R1@M-R@M1)
        aux=[]
        for X,Y in ((b0,b1),(c0,c1)): aux.append((Pm(0,0,X),Pm(0,0,Y),dd,Pm(1,1,X),Pm(1,1,Y)+Pm(0,0,Y)))
        if not full: return aux
        dA=c(d*d+1j*s.om*s.j-s.l0); j2=s.j**2; t2,t3,t4=c(2*al[2]*ij*d-al[1]*ij-al2[2]*j2+.25-j2),c(2*al[3]*ij*d-2*al[2]*ij-al2[3]*j2),c(2*al[4]*ij*d-3*al[3]*ij-al2[4]*j2); a_=lambda q: c(2*al[q]*ij); t1=c(2*al[1]*ij*d); J=c(ij)
        def apply(X,Y):
            e=[]
            for q in range(5):
                Z=big(F[q],X)
                if q: Z+=big(F[q-1],Y)
                e.append(Pm(0,0,Z))
            x,y=Pm(0,0,X),Pm(0,0,Y); S0=-Pm(1,1,X); S1=-Pm(1,1,Y)-y
            g=[lambda: dA*x-Pm(2,0,X),lambda: t1*x+2j*J*Pm(1,0,X)-2*dd*Pm(1,1,X)+dA*y-Pm(2,0,Y),lambda: t2*x+2*Pm(1,1,X)+Pm(2,2,X)+a_(1)*S0+2*dd*S1+t1*y+2j*J*Pm(1,0,Y),lambda: t3*x+a_(2)*S0+a_(1)*S1+2*y+4*Pm(1,1,Y)+Pm(2,2,Y)+t2*y,lambda: t4*x+a_(3)*S0+a_(2)*S1+t3*y]
            for u,v in zip(e,g): u[:,lo]+=v()
            return e,x,y
        e0,x0,y0=apply(b0,b1); e0[0][0]-=s.D; e1,x1,y1=apply(c0,c1)
        def TK(q,p,X): return Pm(0,0,big(TV[q]*K**p,X))
        vx,vy,wx=TK(0,2,b0),TK(0,2,b1),TK(1,2,b0); e1[0]-=vx; e1[0][:,lo]-=x0; e1[1]-=vy+wx; e1[1][:,lo]-=y0
        e2=[-TK(0,2,c0)+TK(0,3,b0),-TK(0,2,c1)-TK(1,2,c0)+TK(0,3,b1)+TK(1,3,b0)]; e2[0][:,lo]-=x1; e2[1][:,lo]-=y1; return e0,e1,e2,[TK(0,3,c0)-TK(0,4,b0)],aux
    def emb(s,X): Z=np.zeros(X.shape[:-2]+(2*s.Mo+1,s.L),complex); Z[...,s.lo,:]=X; return Z
    def coef(s,X): return np.tensordot(s.Td,X,(1,0))
    def arrays(s,kind,d,R):                                # the Chebyshev coefficient matrices (orders weighted with RA^-q)
        RA=s.RA; J=s.ij[:,None]; ax=lambda a: [a[0],a[1]/RA,a[2]*a[0],a[2]*a[1]/RA,a[3]/RA,a[4]/RA]
        if kind=="com": return [Z for a in s.coefs(d,R,False) for Z in ax(a)+[J*a[0]/RA,J*a[1]/RA**2]]
        e0,e1,e2,e3,A=s.coefs(d,R)
        for E in (e0,e1,e2,e3):
            for q,e in enumerate(E): e*=RA**-q
        return [e for E in (e0,e1,e2,e3) for e in E]+[Z for a in A for Z in ax(a)]
    def norms(s,kind,C,V):                                 # mid: rows 0-4 low part of e0, 5-9 leak part, 10-14 e1, 15-16 e2, 17 e3, 18-23 X0,Y0,dX0,dY0,lX0',lY0'+Y0, 24-29 the same for A1. Spectral norm only where the cheap bound is above the running maximum V
        if kind=="com": return np.array([cheap(c) for c in C])
        hi=np.ones(2*s.Mo+1,bool); hi[s.lo]=False; v=[]
        for q,c in enumerate([c[:,s.lo] for c in C[:5]]+[c[:,hi] for c in C[:5]]+C[5:]):
            b=cheap(c); ix=np.flatnonzero(b>np.maximum(3e-3,V[q] if np.ndim(V) else 0.)) if q<18 else []
            if len(ix): b[ix]=np.minimum(b[ix],spec(c[ix]))
            v.append(b)
        return np.array(v)
    def crude(s,kind,jt,o):                                # bounds of the same functions from the jets (o=0 value, 1 first, 2 second derivative)
        RA,aT=s.RA,s.aTd.T; ax=lambda X,Y: [X("1",0)[o],Y("1",0)[o]/RA,X("d",0)[o],Y("d",0)[o]/RA,s.ld*X("1",1)[o]/RA,(s.ld*Y("1",1)[o]+Y("1",0)[o])/RA]
        if kind=="com": return np.array([z for X,Y in ((s.jX,s.jY),(s.kX,s.kY)) for z in ax(X,Y)+[X("J",0)[o]/RA,Y("J",0)[o]/RA**2]])@aT
        F=np.zeros((30,s.nd)); F[0]=F[5]=jt[0][o]; F[10],F[15],F[17]=jt[1][o],jt[2][o],jt[3][o]; F[18:]=np.array(ax(s.jX,s.jY)+ax(s.kX,s.kY)); return F@aT
    def boxes(s,kind,x0,x1,y0,y1,w=.25):
        """sup of the crude bounds over Re mu in [x0,x1], Im mu in [y0,y1]; proves on the way that R has no pole there"""
        st=[(x0+(x1-x0)*i/a,y0+(y1-y0)*q/b,(x1-x0)/a,(y1-y0)/b) for a in [int(np.ceil((x1-x0)/w))] for b in [int(np.ceil((y1-y0)/w))] for i in range(a) for q in range(b)]; G=0.
        while st:
            a,b,p,q=st.pop(); d,R=s.base(complex(a+p/2,b+q/2)); jt=s.jets(d,R,.5*np.hypot(p,q)*(1+1e-9),.65); s.cnt+=1
            if jt is None: assert p>.015,"pole near %.3f%+.3fi"%(a,b); st+=[(a+i*p/2,b+k*q/2,p/2,q/2) for i in (0,1) for k in (0,1)]; continue
            if kind!="pole": G=np.maximum(G,s.crude(kind,jt,0))
        return G
    def line(s,sig,kind,tol,signs=(1,-1)):
        """suprema over the line Re mu=sig: |x|<=XS uniform nodes in segments (Everett's formula to sixth differences, remainder by Cauchy on discs of radius rho with the crude bounds), then nodes with jets, then the far bound"""
        res=0.; XS=s.segs[-1][1]
        for sign in signs:
            for a,b,rho in s.segs:
                while True:                             # the discs must stay away from the poles of R
                    try: M0=s.boxes(kind,sig-rho,sig+rho,*sorted((sign*(a-rho),sign*(b+rho))),w=.8*rho); break
                    except AssertionError: rho*=.7; assert rho>.05
                g=rho*min(.25,(tol/(26390*M0.sum(1).max()))**(1/12.)); m=max(2,int(np.ceil((b-a)/g))); g=(b-a)/m; rem=26390*(g/rho)**12*M0; V=0.; D2=0.; win=[]
                for i in range(-5,m+6):
                    d,R=s.base(sig+1j*sign*(a+i*g)); C=s.arrays(kind,d,R); s.cnt+=1
                    if 0<=i<=m: V=np.maximum(V,s.norms(kind,C,V))
                    win=roll(win,C); del C
                    if len(win)==3: D2=np.maximum(D2,np.array([cheap(x-2*y+z) for x,y,z in zip(*win)]))
                dif=.43*D2+1e-6;                 # the differences are formed in single precision: 1e-6 covers that
                dif=dif if kind=="com" else np.r_[dif[:5],dif[:5],dif[5:]]; s.info.append((kind[0],round(sign*a,1),m,round(float(M0.sum(1).max())),round(float(rem.sum(1).max()),4),round(float(dif.sum(1).max()),4))); res=np.maximum(res,V+dif+rem)
            x=XS; g=.05*x; prev=None                      # beyond: chords with the second derivative from the jets
            while x<2e4:
                d,R=s.base(sig+1j*sign*x); g=min(1.5*g,.35*x); jt=s.jets(d,R,g)
                while jt is None or s.crude(kind,jt,2).sum(1).max()*g*g/8>.3*tol: g*=.75; assert g>1e-3; jt=s.jets(d,R,g)
                v=s.norms(kind,s.arrays(kind,d,R),0.); s.cnt+=1; res=np.maximum(res,v+e) if prev is not None else res; e=s.crude(kind,jt,2)*g*g/8*UP; res=np.maximum(res,v+e); prev=v; x+=g
            d,R=s.base(sig+1j*sign*x); res=np.maximum(res,s.norms(kind,s.arrays(kind,d,R),0.)+e)
        jt=s.far(2e4); return np.maximum(res,s.crude(kind,jt,0))
    PARTS=("mid+","mid-","com+","com-","pole+","pole-")
    def part(s,l0,name,tol=.007,tolc=.3):                  # one sixth of the work for the centre l0: suprema over a half line, or the pole-free strip
        s.setlam(l0); e_=s.eta; s.cnt=0; s.info=[]; g=1 if name[-1]=="+" else -1; t0=time.time(); r=None
        if name[:3]=="mid": s.segs=[(0.,3.,.4),(3.,7.,.8),(7.,22.,1.5),(22.,60.,3.)]; r=s.line(e_,"mid",tol,(g,))
        elif name[:3]=="com": s.segs=[(0.,3.,.45),(3.,7.,.7),(7.,22.,1.1),(22.,60.,2.2)]; r=s.line(s.sg,"com",tolc,(g,))
        else:                                              # no pole for eta<=Re mu<=sg
            s.boxes("pole",e_,s.sg,*sorted((0.,g*20.)),w=.4); s.boxes("pole",e_,s.sg,*sorted((g*20.,g*200.)),w=1.2); x=200.
            while x<2e4: d,R=s.base((e_+s.sg)/2+1j*g*x); h=.12*x; q=np.hypot(h,(s.sg-e_)/2); assert s.jets(d,R,q) is not None,"pole region"; x+=1.8*h
        return dict(r=r,cnt=s.cnt,info=s.info,res=s.res,sec=time.time()-t0)
    def certify(s,l0,done=None):
        """constants of the disc centre l0 (done: results of part() for the six names)"""
        o=done or {q:s.part(l0,q) for q in s.PARTS}; s.setlam(l0); e_=s.eta; t0=time.time()-sum(v["sec"] for v in o.values()); V=np.maximum(o["mid+"]["r"],o["mid-"]["r"]); C=np.maximum(o["com+"]["r"],o["com-"]["r"]); s.res=max(v["res"] for v in o.values()); s.info=o["mid+"]["info"]+o["com+"]["info"]; n1=sum(o[q]["cnt"] for q in s.PARTS[:4]); s.cnt=sum(v["cnt"] for v in o.values()); sup=s.supv; k0=s.k0
        b=V.sum(1); c=C.sum(1); RA=s.RA; al_,a2,f,M,ar=np.abs(s.al),np.abs(s.al2),s.f,s.M,s.arem; vr1=sum(s.vq[q]*RA**-float(q) for q in range(1,len(s.vq))); vr2=vr1-s.v1/RA
        def order5(z):                                     # orders r^-5 and higher from the suprema of X0,Y0/RA,dX0,dY0/RA,lX0'/RA,(lY0'+Y0)/RA; |alpha'|<=sum q|a_q|r^(-q-1), factor 40 for q<=18
            x,y,dx,dy,lx,sy=z*np.array([1,RA,1,RA,RA,RA]); rest=lambda h,dh: s.Frem*h+2*ar*M*dh+(2*ar*al_.sum()+ar**2)*M*M*h+40*ar*M*h; return RA**-5.*(rest(x,dx)+2*(al_[4]+ar)*M*lx+f[4]*y+2*al_[4]*M*dy+3*al_[3]*M*y+a2[4]*M*M*y+2*(al_[3]+al_[4])*M*sy+(rest(y,dy)+2*ar*M*sy)/RA)
        al=ar*RA**-4.+sum(al_[q]*RA**(1.-q) for q in range(1,5)); dec=np.exp(-(s.sg-e_)*(s.gap-s.width)); w=s.width; cm=[dec*(2*1.5/w*(z[2]+z[3]+z[4]+z[5]/RA+al*(z[6]+z[7]))+6/w**2*(z[0]+z[1])) for z in (c[:8],c[8:])]      # sum |a_q| r^-q <= al/RA for r>=RA
        x0,y0,x1,y1=b[18],b[19],b[24],b[25]; low,leak=b[:5].sum(),b[5:10].sum(); k=k0; g=1e-7
        q=[np.hypot(low,leak)+order5(b[18:24])+s.cut*(x0+y0)+cm[0]+g, b[10:15].sum()+order5(b[24:30])+s.cut*(x1+y1)*1.5+cm[1]+k**2*(vr2*x0+vr1*y0)+g, b[15:17].sum()+k**2*(vr2*x1+vr1*y1)+k**3*(vr2*x0+vr1*y0)+g,
           b[17]+sup*(k**3*y1+k**4*y0)+vr1*(k**3*(x1+y1)+k**4*(x0+y0))+g, (sup+vr1)*k**4*(x1+y1+k*(x0+y0))]
        return dict(l0=l0,q=q,k0=k0,low=low,leak=leak,o5=order5(b[18:24]),com=cm,A=(x0+y0,x1+y1),nodes=(n1,s.cnt),res=s.res,time=time.time()-t0,orders=np.round(b[:18],4),info=s.info)
    def q2(s,o,t): q=o["q"]; assert t*o["k0"]<.9; return q[0]+t*q[1]+t*t*q[2]+t**3*q[3]+t**4*q[4]/(1-t*o["k0"])      # norm of the error of A0+(lam-l0)A1 for all |lam-l0|<=t
    def radius(s,o,q=.5):
        lo,hi=0.,.9/o["k0"]*.99
        if s.q2(o,0.)>q: return 0.
        for _ in range(50): m=(lo+hi)/2; lo,hi=(m,hi) if s.q2(o,m)<=q else (lo,m)
        return lo
if __name__=="__main__":
    ser=np.load(sys.argv[1]); lm,RA,eta=map(float,sys.argv[2:5]); T=Tail(ser,lm,RA,eta,int(sys.argv[5]),int(sys.argv[6])); print("sup f_u %.2f f_v %.2f  Frem %.2e arem %.2e cut %.1e"%(T.supu,T.supv,T.Frem,T.arem,T.cut))
    for z in sys.argv[7:]: o=T.certify(complex(z)); print({k:(v if not isinstance(v,float) else round(v,5)) for k,v in o.items()},"radius for q2=.5: %.4f"%T.radius(o),flush=True)
