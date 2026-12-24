# Ball arithmetic (python-flint). Surface rho=b(t)sqrt(1-t^2), z=z(t), b even / z odd polynomials, t in [-1,1].
# Single layer potentials S[f](x)=int_Gamma f/|x-y| dsigma are enclosed by an explicit harmonic pair (inside u_I, outside u_E, prolate spheroidal
# harmonics with foci +-c): w=S f-u has jumps j0=u_I-u_E, j1=-4 pi f-(d_nu u_E-d_nu u_I); on Gamma |w| <= A |j0|_inf + Lam/(4 pi) |j1|_inf (inner limit), Lam=sup S[1].
import flint, math, numpy as np
from flint import arb,acb,arb_series,arb_poly,arb_mat,ctx
PREC=420; J=44; ctx.prec=PREC; ctx.cap=J
PI=arb.pi()
def up(x): return arb(x.upper()) if isinstance(x,arb) else arb(abs(x).upper())
class TM:   # function on |s|<=h: Taylor series at the centre and a ball enclosing the values on the complex disc |s|<=r
    __slots__=('s','d')
    def __init__(a,s,d): a.s=s; a.d=d
    def _c(a,o): return o if isinstance(o,TM) else TM(arb_series([arb(o)]),acb(o))
    def __add__(a,o): o=a._c(o); return TM(a.s+o.s,a.d+o.d)
    __radd__=__add__
    def __neg__(a): return TM(-a.s,-a.d)
    def __sub__(a,o): o=a._c(o); return TM(a.s-o.s,a.d-o.d)
    def __rsub__(a,o): return a._c(o)-a
    def __mul__(a,o): o=a._c(o); return TM(a.s*o.s,a.d*o.d)
    __rmul__=__mul__
    def __truediv__(a,o):
        o=a._c(o)
        if o.d.contains(0): raise ZeroDivisionError
        return TM(a.s/o.s,a.d/o.d)
    def sqrt(a):
        m=a.d.real.mid(); e=up(abs(a.d-acb(m)))   # Re z>0 on the disc and |sqrt z-sqrt m|=|z-m|/|sqrt z+sqrt m| <= |z-m|/sqrt m
        if not (m>0 and e<m): raise ZeroDivisionError
        m=arb(m).sqrt(); e=up(e/m); return TM(a.s.sqrt(),acb(m+arb(0,e),arb(0,e)))
    def sup(a,h,q):   # sup over the real interval |s|<=h=q r
        S=arb(0); p=arb(1)
        for k in range(min(J,a.s.length())): S+=abs(a.s[k])*p; p*=h
        return up(S+abs(a.d)*arb(q)**J/(1-arb(q)))
    def rng(a,h,q):   # enclosure of the range (value at the centre +- rest)
        S=arb(0); p=arb(h)
        for k in range(1,min(J,a.s.length())): S+=abs(a.s[k])*p; p*=h
        S+=abs(a.d)*arb(q)**J/(1-arb(q)); return a.s[0]+arb(0,up(S))
def leg2mono(c):   # Legendre coefficients (list of arb) -> arb_poly
    P0=arb_poly([1]); P1=arb_poly([0,1]); X=arb_poly([0,1]); s=P0*c[0]
    if len(c)>1: s+=P1*c[1]
    for n in range(1,len(c)-1):
        P0,P1=P1,(X*P1*(2*n+1)-P0*n)*(arb(1)/(n+1))
        s+=P1*c[n+1]
    return s
def tmpoly(p,c,r):
    q=p(arb_poly([c,1])); co=q.coeffs() or [arb(0)]; R=arb(0); pw=arb(r)
    for a in co[1:]: R+=abs(a)*pw; pw*=r
    R=up(R); return TM(arb_series(co[:J],prec=J),acb(co[0]+arb(0,R),arb(0,R)))
def yleg(m,lmax):  # monomial forms of the orthonormal associated Legendre functions divided by (1-t^2)^(m/2)
    f=arb(1)
    for k in range(1,m+1): f*=arb(2*k-1)
    c=(arb(2*m+1)/2/arb(math.factorial(2*m))).sqrt()*f; X=arb_poly([0,1]); o=[arb_poly([c]),X*(c*arb(2*m+3).sqrt())]
    for l in range(m+2,lmax+1):
        a=(arb(4*l*l-1)/(l*l-m*m)).sqrt(); b=(arb((l-1)**2-m*m)/(4*(l-1)**2-1)).sqrt(); o.append((X*o[-1]-o[-2]*b)*a)
    return o[:lmax-m+1]
def famP(m,M,x,one):
    v=1
    for k in range(1,m+1): v*=2*k-1
    A=[None]*(M+1); A[m]=one*v
    if M>m: A[m+1]=x*A[m]*(2*m+1)
    for n in range(m+1,M): A[n+1]=(x*A[n]*(2*n+1)-A[n-1]*(n+m))/(n-m+1)
    return A
def famQ(M,x,one):   # Q_n and Q_n', Q_n'' for m=0,1 : list q[m][n] ; upward recursion in high precision
    q=[one*0]*(M+2); L=((x+1)/(x-1)).log()/2 if not isinstance(x,TM) else None
    q[0]=L; q[1]=x*L-1
    for n in range(1,M+1): q[n+1]=(x*q[n]*(2*n+1)-q[n-1]*n)/(n+1)
    D=1/(x*x-1); q1=[-D]+[(x*q[n]-q[n-1])*n*D for n in range(1,M+2)]
    q2=[2*x*D*D]+[(x*q1[n]*(n-1)-q1[n-1]*(n+1))*D for n in range(1,M+2)]
    q3=[2*D*D-8*x*x*D*D*D]+[(x*q2[n]*(n-2)-q2[n-1]*(n+2))*D for n in range(1,M+2)]
    return [q,q1,q2,q3]
class Geo:   # all geometric quantities from the exact polynomials p[...] evaluated at a point / as series / as TM
    def __init__(g,t,p,c,sq):
        for k in p: setattr(g,k,p[k])
        g.t=t; g.cf=c; g.g=sq(g.g2); g.nr=g.z1/g.g; g.nz=g.A/g.g; g.k2=g.z1/(g.g*g.b); g.k1=g.nk1/(g.g2*g.g); g.xn=g.nxn/g.g; g.mu=g.b*g.g
        g.h=g.b/g.g; g.h1=g.nh1/(g.g2*g.g); g.eh=g.pe/(g.b*g.g)   # h=b/g, h', (1-h^2)/(h(1-t^2))
        Rp=sq(g.rp2); Rm=sq(g.rm2); g.xi=(Rp+Rm)/(2*c); g.et=(Rp-Rm)/(2*c); dp=g.npd/(g.g*Rp); dm=g.nmd/(g.g*Rm); g.dxi=(dp+dm)/(2*c); g.det=(dp-dm)/(2*c)
def ellipse(g):   # upper bound Y>=1 of (|eta-1|+|eta+1|)/2 on the disc; |P_n^(m)(eta)| <= P_n^(m)(Y)
    e0=arb(g.et.s[0].mid()); re=up(abs(g.et.d-acb(e0))); Y=arb(1)
    for k in range(24):
        th=PI*(arb(2*k+1)/24)+arb(0,1)*PI/24; zz=acb(e0)+acb(re*th.cos(),re*th.sin()); Y=max(Y,up((abs(zz-1)+abs(zz+1))/2),key=lambda q:float(q.mid()))
    # second bound: w=1-eta^2=rho^2/(c^2(xi^2-1)); (|eta-1|+|eta+1|)^2/4=(1+|w|+|1-w|)/2; with |w-w0|<=e: |w|<=Re w+(Im w)^2/(2 Re w), same for 1-w
    x2=g.xi*g.xi-1
    if not x2.d.contains(0):
        w=(g.R2*g.b*g.b/(x2*(g.cf*g.cf))).d; w0=arb(w.real.mid()); e=up(abs(w-acb(w0)))
        if w0-e>0 and 1-w0-e>0: Z=(1+e*e/4*(1/(w0-e)+1/(1-w0-e))).sqrt()
        else: Z=((1+up(abs(w))+up(abs(1-w)))/2).sqrt()
        Z=up(Z); Y=Z if Z<Y else Y
    return Y if Y>1 else arb(1)
class Surf:
    def __init__(s,bc,zc,c,M):   # Legendre coefficients (arb), focal length, largest degree
        s.bc=bc; s.zc=zc; s.pb=leg2mono(bc); s.pz=leg2mono(zc); s.pp=[s.pb,s.pb.derivative(),s.pb.derivative().derivative(),s.pz,s.pz.derivative(),s.pz.derivative().derivative()]
        s.c=arb(c); s.M=M; s.sc={}; b,b1,b2,z,z1,z2=s.pp; R2=arb_poly([1,0,-1]); T=arb_poly([0,1]); C=arb_poly([s.c]); A=T*b-R2*b1; Ap=b+T*b1*3-R2*b2; r2=R2*b*b
        s.P=dict(b=b,z=z,z1=z1,R2=R2,A=A,g2=A*A+R2*z1*z1,rp2=r2+(z+C)*(z+C),rm2=r2+(z-C)*(z-C),nxn=R2*b*z1+z*A,npd=R2*b*z1+(z+C)*A,nmd=R2*b*z1+(z-C)*A,nk1=z1*(R2*Ap+T*A)-A*R2*z2,x2=r2+z*z,pe=z1*z1-b*b-T*b*b1*2+R2*b1*b1); s.P['nh1']=b1*s.P['g2']-b*s.P['g2'].derivative()*(arb(1)/2)
        F1=r2.derivative(); N=F1.derivative()*z1-F1*z2; N1=N.derivative()*z1-N*z2*3; N2=N1.derivative()*z1-N1*z2*4; s.PF=dict(N=N,N1=N1,N2=N2)   # F=rho^2 as function of z: F''=N/z'^3, d/dt F''=N1/z'^4, d2/dt2 F''=N2/z'^5
    def at(s,t):
        t=arb(t); return Geo(t,{k:p(t) for k,p in s.P.items()},s.c,lambda x:x.sqrt())
    def basis(s,m,g,one,bnd=None):   # values and normal derivatives (divided by R^m) of the harmonics; bnd=TM: only bounds on the disc
        M=s.M
        if bnd is None:
            x,e=g.xi,g.et; Pe=famP(m,M,e,one); Pe1=famP(m+1,M,e,one); Pi=famP(m,M,x,one); Pi1=famP(m+1,M,x,one); Q=famQ(M,x,one); Qi,Qi1=Q[m],Q[m+1]; bm=one if m==0 else g.b if m==1 else g.b*g.b; nrm=(g.nr if m==1 else 2*g.b*g.nr) if m else None
            Z=one*0; Pe1[m]=Z; Pi1[m]=Z; I=[];dI=[];E=[];dE=[]
            u=g.dxi*bm; w=g.det*bm
            for n in range(m,M+1):
                I.append(bm*(Pi[n]*Pe[n])); E.append(bm*(Qi[n]*Pe[n])); d=Pi1[n]*Pe[n]*u+Pi[n]*Pe1[n]*w; f=Qi1[n]*Pe[n]*u+Qi[n]*Pe1[n]*w
                if m: d+=Pi[n]*Pe[n]*nrm; f+=Qi[n]*Pe[n]*nrm
                dI.append(d); dE.append(f)
            return I,dI,E,dE
        x0=arb(g.xi.s[0].mid()); r=up(abs(g.xi.d-acb(x0))); lo=x0-r
        if not lo>1: raise ZeroDivisionError
        X=x0+r; Y=ellipse(g)
        one=arb(1); Pe=famP(m,M,Y,one); Pe1=famP(m+1,M,Y,one); Pi=famP(m,M,X,one); Pi1=famP(m+1,M,X,one); Q=famQ(M,lo,one); Qi=[up(abs(q)) for q in Q[m]]; Qi1=[up(abs(q)) for q in Q[m+1]]
        Pe1[m]=Pi1[m]=arb(0); ab=lambda f: up(abs(f.d)); bm=one if m==0 else ab(g.b)**m; u=ab(g.dxi)*bm; w=ab(g.det)*bm; nr=ab(g.nr)*(1 if m<2 else 2*ab(g.b)); I=[];dI=[];E=[];dE=[]
        for n in range(m,M+1):
            I.append(bm*Pi[n]*Pe[n]); E.append(bm*Qi[n]*Pe[n]); d=Pi1[n]*Pe[n]*u+Pi[n]*Pe1[n]*w; f=Qi1[n]*Pe[n]*u+Qi[n]*Pe1[n]*w
            if m: d+=Pi[n]*Pe[n]*nr; f+=Qi[n]*Pe[n]*nr
            dI.append(d); dE.append(f)
        return I,dI,E,dE
    def nodes(s,Np):   # positive Gauss nodes of degree 2Np
        s.Np=Np; s.tw=[arb.legendre_p_root(2*Np,k,True) for k in range(Np)]; s.gn=[s.at(t) for t,w in s.tw]; s.co={}
        for m in (0,1,2):
            B=[s.basis(m,g,arb(1)) for g in s.gn]; n=len(B[0][0])
            sI=[1/max(abs(float(B[i][0][k].mid())) for i in range(Np)) for k in range(n)]
            sE=[arb(1)/max((abs(B[i][2][k]) for i in range(Np)),key=lambda q:q.mid()) for k in range(n)]; sE=[arb(q.mid()) for q in sE]; sI=[arb(q) for q in sI]
            s.sc[m]=(sI,sE); s.co[m]={}
            for par in (0,1):
                ks=list(range(par,n,2))
                rows=[[B[i][0][k]*sI[k] for k in ks]+[-B[i][2][k]*sE[k] for k in ks] for i in range(Np)]+[[B[i][1][k]*sI[k] for k in ks]+[-B[i][3][k]*sE[k] for k in ks] for i in range(Np)]
                A=arb_mat(rows).mid(); s.co[m][par]=(ks,A,rows,(A.transpose()*A).mid())
    def fit(s,m,par,F):   # F: list of rows (Np values each) of densities f/R^m ; returns coefficient lists (approximate, exact balls) and traces at the nodes
        ks,A,rows,N=s.co[m][par]; Np=s.Np; nf=len(F); K=len(ks); rhs=arb_mat([[0]*nf]*Np+[[4*PI*F[j][i] for j in range(nf)] for i in range(Np)]).mid()
        U=N.solve((A.transpose()*rhs).mid(),algorithm='approx').mid(); D=A*U-rhs; fr=max(abs(float(D[i,j])) for i in range(2*Np) for j in range(nf)); s.fr=max(getattr(s,'fr',0),fr); s.um=max(getattr(s,'um',0),max(abs(float(U[i,j])) for i in range(2*K) for j in range(nf)))
        tr=arb_mat([r[:K] for r in rows[:Np]])*arb_mat([[U[i,j] for j in range(nf)] for i in range(K)])
        return dict(m=m,par=par,ks=ks,U=U,nf=nf),[[tr[i,j] for i in range(Np)] for j in range(nf)]
    def tm(s,c,r):
        c=arb(c); r=arb(r); t=TM(arb_series([c,1],prec=J),acb(c+arb(0,r),arb(0,r))); g=Geo(t,{k:tmpoly(p,c,r) for k,p in s.P.items()},s.c,lambda x:x.sqrt()); g.c0=c; g.r0=r; return g
    def series(s,g):  # the series parts only
        class O: pass
        o=O()
        for k in ('b','nr','xi','et','dxi','det'): setattr(o,k,getattr(g,k).s)
        return o
    def growth(s,g):   # log of the growth of the harmonics of degree M from the centre to the disc
        x0=float(g.xi.s[0].mid()); rx=float(abs(g.xi.d-g.xi.s[0]).upper()); 
        if rx>=0.8*(x0-1): return 1e9
        Y=max(1.,float(ellipse(g).mid())); ac=np.arccosh
        return s.M*(ac(Y)+max(ac(x0+rx)-ac(x0),ac(x0)-ac(x0-rx)))
    def cover(s,q,hmax=0.08,hmin=1e-4,Gmax=18.):   # intervals [c-h,c+h] covering [0,1], discs of radius h/q
        a=0.0; out=[]
        while a<1:
            h=hmax if not out else min(hmax,out[-1][1]*1.6)
            while True:
                hh=min(h,(1-a)/2); hh=math.ldexp(math.ceil(math.ldexp(hh,40)),-40); c=a+hh
                try: g=s.tm(c,arb(hh)/arb(q)); ok=s.growth(g)<Gmax; why='growth'
                except ZeroDivisionError: ok=False; why='zero'
                if ok: break
                h*=.8
                if h<hmin: raise RuntimeError('cover %g %s'%(a,why))
            out.append((c,hh,g)); s.why=why; a=c+hh*(1-1e-9)
        return out
    def certify(s,m,cov,q,fits,dens):   # dens: list (per fit) of functions g(TM geo)->list of TM densities f/R^m. returns sup|j0|, sup|j1| per f and TM of the traces u_I/R^m per interval
        one=arb_series([1],prec=J); sI,sE=s.sc[m]; res=[[ [arb(0),arb(0)] for _ in range(F['nf'])] for F in fits]; tr=[]
        for (c,h,g) in cov:
            o=s.series(g); B=s.basis(m,o,one); D=s.basis(m,g,None,bnd=True); h=arb(h); row=[]
            for F,dd,rs in zip(fits,dens,res):
                ks=F['ks']; Np=len(ks); U=F['U']; nf=F['nf']; mat=lambda S,sc: arb_mat([[S[k][i]*sc[k] for k in ks] for i in range(J)])
                UI=arb_mat([[U[i,j] for j in range(nf)] for i in range(Np)]); UE=arb_mat([[U[Np+i,j] for j in range(nf)] for i in range(Np)])
                a=mat(B[0],sI)*UI; e=mat(B[2],sE)*UE; da=mat(B[1],sI)*UI; de=mat(B[3],sE)*UE; f=dd(g); rr=[]
                for j in range(nf):
                    bI=bE=bdI=bdE=arb(0)
                    for i,k in enumerate(ks):
                        x=abs(U[i,j])*sI[k]; y=abs(U[Np+i,j])*sE[k]; bI+=x*D[0][k]; bdI+=x*D[1][k]; bE+=y*D[2][k]; bdE+=y*D[3][k]
                    bl=lambda B: acb(arb(0,up(B)),arb(0,up(B)))
                    uI=TM(arb_series([a[i,j] for i in range(J)],prec=J),bl(bI)); uE=TM(arb_series([e[i,j] for i in range(J)],prec=J),bl(bE)); dI=TM(arb_series([da[i,j] for i in range(J)],prec=J),bl(bdI)); dE=TM(arb_series([de[i,j] for i in range(J)],prec=J),bl(bdE))
                    j0=(uI-uE).sup(h,q); j1=(dE-dI+f[j]*(4*PI)).sup(h,q); rs[j][0]=max(rs[j][0],j0,key=lambda v:float(v.mid())); rs[j][1]=max(rs[j][1],j1,key=lambda v:float(v.mid())); rr.append(uI)
                row.append(rr)
            tr.append(row)
        return res,tr
