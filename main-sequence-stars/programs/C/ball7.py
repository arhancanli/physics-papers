#!/usr/bin/env python3
# PROGRAM C, written from the formulas of Section 2 of the paper only; it shares no code with programs A and B.  Method: BRUTE PRECISION.  A Taylor star of high order in several hundred bits; the defect of
# each Taylor polynomial is bounded by Cauchy's estimate on a complex disc (ball arithmetic, python-flint); errors grow at most like exp(|A| h) (entrywise, no frames, no
# cancellation used); parameter box 1e-60, so all second-order effects are tiny.  Inner variables: x=r^2 at the centre, then ln x; OUTER VARIABLE: ln P (not ln T, not r).
import sys,time,resource
from flint import arb,acb,arb_series,arb_mat,fmpq,ctx
import argparse
Q=lambda s:arb(fmpq(*(lambda a,b:(int(a.replace('.','')),10**b))(s.split('e')[0],len(s.split('e')[0].split('.')[1]) if '.' in s else 0)))*(arb(10)**int(s.split('e')[1]) if 'e' in s else 1)
def ser(l): return arb_series(l,prec=ctx.cap)
# ---- first derivatives (4 state variables); None = 0
class D:
    __slots__=('v','d')
    def __init__(s,v,d=None): s.v=v; s.d=d or [None]*4
    def __add__(a,b):
        if not isinstance(b,D): return D(a.v+b,a.d)
        return D(a.v+b.v,[y if x is None else x if y is None else x+y for x,y in zip(a.d,b.d)])
    __radd__=__add__
    def __neg__(a): return D(-a.v,[None if x is None else -x for x in a.d])
    def __sub__(a,b): return a+(-b)
    def __rsub__(a,b): return (-a)+b
    def __mul__(a,b):
        if not isinstance(b,D): return D(a.v*b,[None if x is None else x*b for x in a.d])
        def c(x,y):
            u=None if x is None else x*b.v; w=None if y is None else a.v*y
            return w if u is None else u if w is None else u+w
        return D(a.v*b.v,[c(x,y) for x,y in zip(a.d,b.d)])
    __rmul__=__mul__
    def ch(a,v,m): return D(v,[None if x is None else x*m for x in a.d])
def ex(a):
    if isinstance(a,D): v=a.v.exp(); return a.ch(v,v)
    return a.exp()
def lo(a):
    if isinstance(a,D): return a.ch(a.v.log(),1/a.v)
    return a.log()
def iv(a):
    if isinstance(a,D): v=1/a.v; return a.ch(v,-(v*v))
    return 1/a
def val(a): return a.v if isinstance(a,D) else a
# ---- constants and laws, from Section 2 of the paper (cgs); units r: Rsun, m: Msun, l: Lsun
class K: pass
def setup(X='0.70',Z='0.02'):
    X,Z=Q(X),Q(Z); G,c,a,Rg,Ms,Ls,Rs=map(Q,('6.6743e-8','2.99792458e10','7.565733e-15','8.314462618e7','1.98841e33','3.828e33','6.957e10')); pi=arb.pi()
    K.a3=a/3; mu=1/(2*X+3*(1-X-Z)/4+Z/2); K.lcR=(mu/Rg).log(); K.kes=Q('0.2')*(1+X); K.lbf=(Q('4.34e25')*Z*(1+X)/Q('2.82')/((1+X).log()/5).exp()).log(); K.lff=(Q('3.68e22')*(1-Z)*(1+X)).log()
    K.lH=(1/(Q('2.5e-31')*Z/Q('0.02'))).log(); K.Cg=3*Ls/(16*pi*a*c*G*Ms); K.Cp=G*Ms/(2*Rs); K.Ch=Rs/(G*Ms); K.Cm=4*pi*Rs**3/Ms; K.Ce=Ms/Ls; K.sig4pi=pi*a*c*Rs**2/Ls; K.gph=2*G*Ms/(3*Rs**2)
    K.a1=Q('2.38e6')*X*X; K.a2=Q('8.67e27')*X*Z/2; K.g=[Q(s) for s in('0.0123','0.0109','0.0009','0.0027','-0.00778','-0.000149')]; K.b1=Q('33.80');K.b2=Q('152.28'); K.l6=arb(10**6).log(); K.h=arb(1)/2; K.th=arb(1)/3; K.e8=arb(4)/5; K.e35=arb(7)/2
def gas(p,t):
    P=ex(p); T4=ex(t*4); Pr=T4*K.a3; Pg=P-Pr; lr=lo(Pg)-t+K.lcR; return P,T4,Pr,Pg,lr
def kappa(lr,t):   # one inverse only: k1/(1+k1/kH)
    k1=ex(lr*K.e8-t*K.e35+K.lbf)+ex(lr-t*K.e35+K.lff)+K.kes; return k1*iv(k1*ex(K.lH-lr*K.h-t*9)+1)
def eps(lr,t):
    u=ex((t-K.l6)*K.th); w=iv(u); g=K.g; return ex(lr)*w*w*(((u*g[2]+g[1])*u+g[0])*u*K.a1*ex(w*(-K.b1))+ex(w*(-K.b1))*K.a1+(((u*g[5]+g[4])*u+g[3])*u+1)*K.a2*ex(w*(-K.b2)))
def grads(p,t,P,Pr,Pg,ka,lm):   # lm = l/m
    gr=lm*ex(p-t*4)*ka*K.Cg; z=Pr*(P*4+Pg)*iv(Pg*Pg); return gr,(z+1)*iv(z*4+arb(5)/2)
def fin(p,t,mu,la,reg,x,mode):  # inner field; mode A: (dp/dx,dt/dx,density,density), mode B: derivative in ln x
    P,T4,Pr,Pg,lr=gas(p,t); rho=ex(lr); gr,ga=grads(p,t,P,Pr,Pg,kappa(lr,t),la*iv(mu)); dp=mu*ex(lr-p)*(-K.Cp); dt=dp*(ga if reg else gr); r1=rho*K.Cm; r2=r1*eps(lr,t)*K.Ce; g=gr*iv(ga)-1
    if mode=='A': return [dp,dt,r1,r2],g
    return [dp*x,dt*x,r1*K.h-mu*(3*K.h),r2*K.h-la*(3*K.h)],g
def fout(q,t,z,m,l,reg):         # outer field, variable q = ln P
    P,T4,Pr,Pg,lr=gas(D(q) if isinstance(t,D) else q,t); rho=ex(lr); qq=D(q) if isinstance(t,D) else q; im=iv(m); gr,ga=grads(qq,t,P,Pr,Pg,kappa(lr,t),l*im); dz=ex(z+qq-lr)*im*(-K.Ch); dm=ex(z*3)*rho*dz*K.Cm; return [ga if reg else gr,dz,dm,dm*eps(lr,t)*K.Ce],gr*iv(ga)-1
up=lambda a:arb(a.upper()) if isinstance(a,arb) else arb(abs(a).upper())
def mag(a): return arb(abs(a if not isinstance(a,(int,float)) else arb(a)).upper())
def ball(c,r): r=mag(arb(r)); c=arb(c); return acb(c+arb(0,r),arb(0,r))
def solve(B,a):  # x with a+Bx<=x (all >=0): bounds (1-B)^{-1}a
    n=len(a); x=[a[i]*arb('1.01')+arb(2)**(-3*ctx.prec) for i in range(n)]
    for it in range(400):
        y=[mag(a[i]+sum(B[i][j]*x[j] for j in range(n))) for i in range(n)]
        if all(y[i]*(1+arb(2)**-60)<x[i] for i in range(n)): return x
        x=[(y[i]*arb('1.05') if y[i]*arb('1.01')>x[i] else x[i]) for i in range(n)]
    raise Exception('no contraction')
def emat(A,h): return [[mag(q) for q in r] for r in (arb_mat(A)*h).exp().tolist()]
class Star:
    def __init__(s,N,prec,kap,frac,rig,box=None,log=False,Xc='4e-4'): s.N=N;ctx.prec=prec;ctx.cap=N+1;s.kap=arb(kap);s.frac=frac;s.rig=rig;s.box=box;s.log=log;s.nst=0;s.grow=0.;s.edges=[];s.Xc=Xc;s.zone=0.;s.fr=[]
    # one step.  kind 'A' (centre, singular operator), 'B' (ln x), 'C' (ln P).  y0 list of arb (midpoints), returns polynomials, V polynomials
    def taylor(s,kind,y0,par,reg):   # Taylor coefficients by Newton doubling: y correct to order k -> 2k+1 through e = r + I[A e]
        N=s.N; X=par.get('X'); A_=kind=='A'; one=lambda:arb_series([1],prec=ctx.cap)
        if A_: ctx.cap=1; ff,_=s.field(kind,[ser([y0[0]]),ser([y0[1]]),ser([1]),ser([1])],par,reg); y0=[y0[0],y0[1],cf(ff[2],0)/3,cf(ff[3],0)/3]
        c=[[a] for a in y0]; k=0
        while k<N:
            k2=min(2*k+1,N); ctx.cap=k2+1; F,_=s.field(kind,[D(ser(a),[one() if i==j else None for j in range(4)]) for i,a in enumerate(c)],par,reg)
            f=[pad(q.v,k2+1) for q in F]; A=[[None if q.d[j] is None else pad(q.d[j],k2+1) for j in range(4)] for q in F]; e=[[arb(0)]*(k2+1) for i in range(4)]; c=[a+[arb(0)]*(k2+1-len(a)) for a in c]
            conv=lambda i,m:sum((dot(A[i][l][0:m-k],e[l][k+1:m+1][::-1]) for l in range(4) if A[i][l] is not None),arb(0))
            for m in range(k+1,k2+1):
                for i in range(4):
                    if A_ and i>1: e[i][m]=f[i][m]/(2*m+3)-c[i][m]+conv(i,m)/(2*m+3)
                    else: w=(X if A_ else 1); e[i][m]=f[i][m-1]*w/m-c[i][m]+conv(i,m-1)*w/m
            c=[[a+b for a,b in zip(c[i],e[i])] for i in range(4)]; k=k2
        ctx.cap=N+1; return [ser([q.mid() for q in a]) for a in c]
    def field(s,kind,y,par,reg,sv=None):
        # sv: the local variable (series or acb ball)
        if kind=='A': return fin(*y,reg,None,'A')
        if sv is None: sv=arb_series([0,1],prec=ctx.cap)
        if kind=='B': return fin(*y,reg,(sv).exp()*par['x0'],'B')
        return fout(sv+par['q0'],*y,reg)
    def varpol(s,kind,A,nc):  # V' = A V as polynomials
        N=s.N; I=[[arb(int(i==j)) for j in range(nc)] for i in range(4)]; A=[[None if a is None else list(a)+[arb(0)]*(N+1-len(list(a))) for a in r] for r in A]
        co=[[[I[i][j] if not(kind=='A' and i>1) else arb(0)] for j in range(nc)] for i in range(4)]
        # order by order with dot products
        rev=lambda L:L[::-1]
        def term(i,j,k,upto):
            r=arb(0)
            for l in range(4):
                a=A[i][l]
                if a is None: continue
                c=co[l][j]; n=min(len(c),k+1); r+=dot(a[k-n+1:k+1],c[:n][::-1])
            return r
        for k in range(N):
            if kind=='A':
                for j in range(nc):   # density rows at order k need V rows 0,1 at order k (known) ; rows 2,3 do not enter the densities
                    for i in(2,3): co[i][j]=co[i][j][:k]+[term(i,j,k,0)/(2*k+3)]
                    a=[term(i,j,k,0)*s.Xs/(k+1) for i in(0,1)]
                    for i in(0,1): co[i][j].append(a[i])
            else:
                n=[[term(i,j,k,0)/(k+1) for j in range(nc)] for i in range(4)]
                for i in range(4):
                    for j in range(nc): co[i][j].append(n[i][j])
        if kind=='A':
            for j in range(nc):
                for i in(2,3): co[i][j]=co[i][j][:N]+[term(i,j,N,0)/(2*N+3)]
        return [[[c.mid() for c in co[i][j]] for j in range(nc)] for i in range(4)]
    def step(s,kind,y0,par,reg,hmax,st,nc=4,edge=0,wantV=True):
        # st: dict e (error at u0), dev (deviation for all u in the box), V (4 x np arb matrix or None)
        N=s.N; s.Xs=par.get('X'); y=s.taylor(kind,y0,par,reg); s.nst+=1
        dual=lambda yy:[D(v,[(None if i!=j else ONE(v)) for j in range(4)]) for i,v in enumerate(yy)]
        ONE=lambda v:arb_series([1],prec=ctx.cap) if isinstance(v,arb_series) else acb(1)
        # radius of convergence from the last coefficients
        R=1e9; FD,GD=s.field(kind,dual(y),par,reg)   # g has its own singularities in a convective layer, so it is included
        for a in y+[GD.v]:
            a=pad(a,N+1); top=max(1e-3,min(1.,float(mag(a[0]))))
            for k in range(N-8,N+1):
                if a[k]!=0: R=min(R,float(((mag(a[k])/top).log()/(-k)).exp()))
        def disc(rho):   # everything on the complex disc |s|<=rho; None if the balls are too large there
            pw=[arb(1)]
            for k in range(N+1): pw.append(pw[-1]*rho)
            cs=[pad(a,N+1) for a in y]; rad=[mag(sum((abs(c[k])*pw[k] for k in range(1,N+1)),arb(0))) for c in cs]; drad=[mag(sum((abs(c[k])*k*pw[k-1] for k in range(1,N+1)),arb(0))) for c in cs]
            Fd,Gd=s.field(kind,dual([ball(cs[i][0],rad[i]) for i in range(4)]),par,reg,ball(0,rho)); Md=[mag(F.v) for F in Fd]; Ad=[[arb(0) if F.d[j] is None else mag(F.d[j]) for j in range(4)] for F in Fd]
            return (pw,cs,drad,Gd,Md,Ad) if all(m.is_finite() for m in Md+[mag(Gd.v)]+sum(Ad,[])) else None
        rho=arb(s.frac*R)
        if s.rig:
            if kind=='A': rho=min(rho,arb(s.kap),key=float)
            for it in range(30):
                DD=disc(rho)
                if DD: break
                rho=arb(float(rho)*.8)
            else: raise Exception('disc: not analytic '+kind)
            pw,cs,drad,Gd,Md,Ad=DD; s.fr.append(float(rho)/R)
        if kind=='A': h=arb(1); rho=min(rho,arb(s.kap),key=float)
        else: h=arb(float(rho/s.kap)); 
        last=False
        if kind!='A' and h*arb('1.0001')>hmax: h=hmax;last=True
        if kind=='A' and rho<arb('1.5')*h: raise Exception('centre piece too long')
        G=list(GD.v)+[arb(0)]*(N+1-len(list(GD.v))); want=1 if reg else -1; ended=False; pe=lambda a,z:(lambda r:[r:=r*z+c for c in a[::-1]][-1])(arb(0))
        Gr=[c.rad() for c in G]; G=[c.mid() for c in G]
        if edge is not None:   # look for the edge, move the end of the step onto it
            xs=[h*j/40 for j in range(41)]; vs=[pe(G,z)*want for z in xs]
            for j in range(1,41):
                if (vs[j]<0 and vs[j-1]>0 and not(par.get('nodeL') and j<=2)) :
                    a,b=xs[j-1],xs[j]; z=(a+b)/2
                    dG=[k*G[k] for k in range(1,N+1)]
                    for it in range(14): z=(z-pe(G,z)/pe(dG,z)).mid()
                    h=z;ended=True;last=False;break
        out=[pe(list(a)+[arb(0)]*(N+1-len(list(a))),h) for a in y]; res=dict(y=[o.mid() for o in out],h=h,edge=ended,last=last,G=G,pol=y,FD=FD,disc=((Ad,rho) if s.rig else None))
        if not wantV: res['st']=st; return res
        A=[[FD[i].d[j] for j in range(4)] for i in range(4)]; Vc=s.varpol(kind,A,nc); Vh=[[pe(Vc[i][j],h) for j in range(nc)] for i in range(4)]
        if not s.rig: M=arb_mat(4,nc,[Vh[i][j].mid() for i in range(4) for j in range(nc)]); res['st']=dict(e=None,dev=None,V=M*st['V'] if st.get('V') is not None else M); return res
        # ---- rigour.  disc |s|<=rho (evaluated above)
        th=h/rho; tail=mag(arb(2)**0*(th**(N))/(1-th)); hp=[arb(1)]
        for k in range(N+1): hp.append(hp[-1]*h)
        Kn=[h*par['X'],h*par['X'],arb(1)/3,arb(1)/3] if kind=='A' else [h]*4; X=par.get('X')
        fl=[list(F.v)+[arb(0)]*(N+1-len(list(F.v))) for F in FD]
        if kind=='A': de=[mag(sum((abs((fl[i][k-1]*X/k if i<2 else fl[i][k]/(2*k+3))-cs[i][k])*hp[k] for k in range(1 if i<2 else 0,N+1)),arb(0))+Md[i]*tail*(X if i<2 else 1)*h) for i in range(4)]
        else: de=[mag((sum((abs(fl[i][k]-(k+1)*cs[i][k+1])*hp[k] for k in range(N)),arb(0))+(Md[i]+drad[i])*tail)*h) for i in range(4)]
        # |A| on the real step with a polydisc of radius RY in the state
        RY=[mag(c[0])*arb('1e-5')+arb('1e-9') for c in cs]; hr=[mag(sum((abs(c[k])*hp[k] for k in range(1,N+1)),arb(0))) for c in cs]
        def Asup(rg): Fh,Gh=s.field(kind,dual([ball(cs[i][0]+arb(0,hr[i]),RY[i]) for i in range(4)]),par,rg,acb(arb(0,h))); return [[arb(0) if F.d[j] is None else mag(F.d[j]) for j in range(4)] for F in Fh],[mag(F.v) for F in Fh],Gh
        As,Fs,Gh=Asup(reg); assert all(q<arb('1e9') for q in Fs); FL=arb('1e-150') if ctx.prec>=540 else arb(2)**(40-ctx.prec);   # FL: ends of steps are rounded (< 2^-545), |f|<1e9
        ggr=[arb(0) if x is None else mag(x) for x in Gh.d]
        if kind=='A': B=[[As[i][j]*Kn[i] for j in range(4)] for i in range(4)]; prop=lambda v:solve(B,v)
        else: EA=emat(As,h); prop=lambda v:[mag(sum(EA[i][j]*v[j] for j in range(4))) for i in range(4)]
        e1=prop([st['e'][i]+de[i] for i in range(4)]); d1=prop([st['dev'][i]+de[i] for i in range(4)])
        # sign of g along the approximate star, zones at edges
        gt=mag(mag(Gd.v)*tail)+sum((a*b for a,b in zip(Gr,hp)),arb(0))+sum((ggr[i]*d1[i] for i in range(4)),arb(0)); gt=mag(gt); zone=arb(0); dG=[k*G[k] for k in range(1,N+1)]; nL=par.get('nodeL');n=24; gl=lambda a,z:(lambda r:[r:=r*z+c for c in a[::-1]][-1])(arb(0)); lim=None
        for j in range(n):
            z=h*(2*j+1)/(2*n)+arb(0,h/(2*n)*arb('1.0000001')); g=gl(G,z)
            if (nL and j<3) or (ended and j>=n-3):
                sl=gl(dG,z)*(-want if (ended and j>=n-3) else want); assert sl>0,('slope',kind,reg,j,sl); z0=mag((abs(pe(G,h if ended and j>=n-3 else arb(0)))+gt)/arb(sl.lower())); zone=max(zone,z0,key=float); lim=max(lim or arb(0),mag(sl),key=float)
            else: assert g*want>gt,('sign of g',kind,reg,j,g,gt)
        if zone>0:
            Ao,Fo,_=Asup(1-reg); dA=[[As[i][j]+Ao[i][j] for j in range(4)] for i in range(4)]; gz=mag((lim*zone+gt)*2); s.zone=max(s.zone,float(zone)); X1=par['X'] if kind=='A' else arb(1)
            de2=[mag(zone*X1*(Fs[i]+Fo[i])*gz) if (kind=='C' or i==1) else arb(0) for i in range(4)]; ex_=prop(de2); e1=[mag(a+b) for a,b in zip(e1,ex_)]; d1=[mag(a+b) for a,b in zip(d1,ex_)]
        assert all(d1[i]<RY[i]/2 for i in range(4)),'tube'
        # transition matrix: V(h) +- W
        Vs=[[mag(sum((abs(Vc[i][j][k])*hp[k] for k in range(N+1)),arb(0))) for j in range(nc)] for i in range(4)]; Vd=[[mag(sum((abs(Vc[i][j][k])*pw[k] for k in range(N+1)),arb(0))) for j in range(nc)] for i in range(4)]; Vdd=[[mag(sum((abs(Vc[i][j][k])*k*pw[k-1] for k in range(1,N+1)),arb(0))) for j in range(nc)] for i in range(4)]
        Hd=mag(sum((d1[k]/(RY[k]-d1[k]) for k in range(4)),arb(0))); W=[[None]*nc for i in range(4)]; Aser=[[None if a is None else [c for c in list(a)+[arb(0)]*(N+1-len(list(a)))] for a in r] for r in A]; Vser=[[ser(Vc[i][j]) for j in range(nc)] for i in range(4)]
        for j in range(nc):
            col=[]
            for i in range(4):
                pr=arb_series([0],prec=N+1)
                for l in range(4):
                    if A[i][l] is not None: pr=pr+A[i][l]*Vser[l][j]
                pr=list(pr)+[arb(0)]*(N+1-len(list(pr))); v=Vc[i][j]; Mv=sum((Ad[i][l]*Vd[l][j] for l in range(4)),arb(0))
                if kind=='A': dv=sum((abs((pr[k-1]*X/k if i<2 else pr[k]/(2*k+3))-v[k])*hp[k] for k in range(1 if i<2 else 0,N+1)),arb(0))+Mv*tail*(X if i<2 else 1)*h
                else: dv=(sum((abs(pr[k]-(k+1)*v[k+1])*hp[k] for k in range(N)),arb(0))+(Mv+Vdd[i][j])*tail)*h
                q=dv+Kn[i]*Hd*sum((As[i][l]*Vs[l][j] for l in range(4)),arb(0))
                if zone>0: q=q+zone*(par['X'] if kind=='A' else 1)*sum((dA[i][l]*Vs[l][j] for l in range(4)),arb(0))
                col.append(mag(q))
            w=prop(col)
            for i in range(4): W[i][j]=w[i]
        assert all(mag(q)<arb('1e30') for r in As for q in r); M=arb_mat(4,nc,[Vh[i][j]+arb(0,W[i][j]+FL*arb(10)**35*sum((Vs[l][j] for l in range(4)),arb(0))) for i in range(4) for j in range(nc)])
        e1=[mag(e1[i]+out[i].rad()+mag(out[i]-res['y'][i])+FL) for i in range(4)]; d1=[mag(d1[i]+out[i].rad()+mag(out[i]-res['y'][i])+FL) for i in range(4)]
        res['st']=dict(e=e1,dev=d1,V=M*st['V'] if st.get('V') is not None else M); return res
def pad(a,n):
    a=list(a)[:n]; return a+[arb(0)]*(n-len(a))
def cf(a,k):
    a=list(a) if not isinstance(a,list) else a; return a[k] if k<len(a) else arb(0)
def dot(a,b):
    r=arb(0)
    for x,y in zip(a,b): r+=x*y
    return r

def surface(u,M,box):   # start of the outer integration at the fixed value q0 of ln P; box: half widths for lnR,lnL,M
    b=lambda a,r:a+arb(0,r); lR,lL,MM=b(u[2],box[0]),b(u[3],box[1]),b(M,box[2]); th=lambda R,L:(L-2*R-K.sig4pi.log())/4
    def q(w,t,R,m): return w+lo(kappa(w-t+K.lcR,t))-(K.gph*m).log()+R*2
    t0=th(u[2],u[3]); a,c=arb(0),arb(30)
    for i in range(60):
        z=(a+c)/2; z=z.mid()
        if q(z,t0,u[2],M)>0:c=z
        else:a=z
    w=a
    for i in range(9):
        Z=q(D(w,[arb(1),None,None,None]),t0.mid(),u[2],M); w=(w-q(w,t0,u[2],M)/Z.d[0]).mid()
    def enc(R,L,m):   # interval Newton
        t=th(R,L); wr=arb(2)**(-ctx.prec//2)
        qq=mag(q(w,t,R,m))
        wr=mag(qq*2); W=w+arb(0,wr)
        for i in range(30):
            Z=q(D(W,[arb(1),None,None,None]),D(t,[None,arb(1),None,None]),R,m); n=w-q(w,t,R,m)/Z.d[0]
            if W.contains(n) and Z.d[0]>0: return t,n,Z
            wr=wr*4; W=w+arb(0,wr)
        raise Exception('surface')
    t,W,Z=enc(u[2],u[3],M); P=W.exp()+K.a3*(4*t).exp(); q0=P.log().mid(); d0=P.log()-q0
    t2,W2,Z2=enc(lR,lL,MM); Pg=W2.exp();Pr=K.a3*(4*t2).exp();P2=Pg+Pr; dt=[arb(-1)/2,arb(1)/4,arb(0)]; dq=[arb(2),arb(0),-1/MM]; dw=[-(Z2.d[1]*dt[j]+dq[j])/Z2.d[0] for j in range(3)]; dp=[(Pg*dw[j]+4*Pr*dt[j])/P2 for j in range(3)]
    dl=mag(P2.log()-q0); y=[t2,lR,MM,lL.exp()]; yb=[a+arb(0,mag(a)*arb('1e-20')) for a in y]; assert dl<arb('1e-25'); f,g=fout(q0+arb(0,dl),*[D(v,[arb(int(i==j)) for j in range(4)]) for i,v in enumerate(yb)],0); assert g.v<0; dy=[[dt[0],dt[1],arb(0)],[arb(1),arb(0),arb(0)],[arb(0),arb(0),arb(1)],[arb(0),lL.exp(),arb(0)]]
    V=[[dy[i][j]-f[i].v*dp[j] for j in range(3)] for i in range(4)]; V=[[V[i][j]+arb(0,2*dl*sum((mag(f[i].d[k])*mag(V[k][j]) for k in range(4) if f[i].d[k] is not None),arb(0))) for j in range(3)] for i in range(4)]
    y0=[t-f[0].v*d0,u[2]-f[1].v*d0,M-f[2].v*d0,u[3].exp()-f[3].v*d0]; ym=[a.mid() for a in y0]; e=[mag(a-b) for a,b in zip(y0,ym)]; dev=[mag(e[i]+sum((mag(V[i][j])*box[j] for j in range(3)),arb(0))) for i in range(4)]
    return q0,ym,dict(e=e,dev=dev,V=arb_mat(4,3,sum(V,[]))),t,g.v
def g0fun(p,t):
    P,T4,Pr,Pg,lr=gas(p,t); gr,ga=grads(p,t,P,Pr,Pg,kappa(lr,t),eps(lr,t)*K.Ce); return gr*iv(ga)-1,gr
def shoot(u,M,S,box,core='auto',wantV=True,xm='0.04',verb=0):
    u=[a.mid() for a in u]; g0,gr0=g0fun(u[0],u[1]); reg=int(g0>0) if core=='auto' else core; inf=dict(g0=g0,gr0=gr0); z4=[arb(0)]*4
    st=dict(e=z4,dev=[box[0],box[1],arb(0),arb(0)],V=None); X=Q(S.Xc); par=dict(X=X); force=(core==-1)
    if core==-1: reg=0
    if core=='onset': reg=0; par['nodeL']=True
    r=S.step('A',[u[0],u[1],None,None],par,reg,None,st,2,edge=(0 if reg else None),wantV=wantV); inf['gx']=r['G'][1]/X; x=X*r['h']; y=r['y'];st=r['st']; nl=False; inf['xc']=arb(0)
    if getattr(S,'seven',False): w=kickseries(S,r,X,u,box); st['V']=arb_mat(4,3,[st['V'][i,j] if j<2 else w[i] for i in range(4) for j in range(3)])
    if reg: assert r['edge'],'core edge not found'; inf['xc']=x; reg=0; nl=True
    zz=x.log(); ze=Q(xm).log(); zz=zz.mid(); eX=mag(x.log()-zz)
    if S.rig: st['e']=[mag(a+eX*10**9) for a in st['e']]   # start of ln x rounded, |f|<1e9
    last=False
    while not last:
        r=S.step('B',y,dict(x0=zz.exp(),nodeL=nl),0,(ze-zz),st,4,edge=None if force else 0,wantV=wantV); assert not r['edge']; nl=False; zz=(zz+r['h']); zz=zz.mid(); y=r['y'];st=r['st'];last=r['last']
    nin=S.nst; Pm=y[0]; xm=Q(xm); x32=(xm.log()*3/2).exp(); yi=[y[1],xm.log()/2,y[2]*x32,y[3]*x32]; si=st
    q,yo,st,t,gs=surface(u,M,box[2:]); reg=0; nl=False; last=False; ed=[]
    inf['surf']=st
    while not last:
        r=S.step('C',yo,dict(q0=q,nodeL=nl),reg,Pm-q,st,4,edge=0,wantV=wantV); q=(q+r['h']).mid(); yo=r['y'];st=r['st'];last=r['last']; nl=False
        if r['edge']: ed.append([q]+yo); reg=1-reg; nl=True
    assert reg==0 and len(ed)==2,('layers',len(ed)); inf['edges']=ed; inf['n']=(nin,S.nst-nin); inf['match']=(yo,Pm); inf['dev']=(st['dev'] or [0])+(si['dev'] or [0])
    if S.rig:
        Eo,Ei=[arb(0,a) for a in st['e']],[arb(0,a) for a in si['e']]; yb=[yi[0]+arb(0,si['dev'][1]),yi[1],yi[2]+arb(0,si['dev'][2]),yi[3]+arb(0,si['dev'][3])]
    else: Eo=Ei=[arb(0)]*4; yb=yi
    if not wantV: return [(a-b) for a,b in zip(yo,yi)],None,inf
    dl=si['dev'][0] if S.rig else arb(0); yb=[a+arb(0,mag(a)*arb('1e-20')) for a in yb] if S.rig else yb; f,g=fout(Pm+arb(0,dl),*[D(v,[arb(int(i==j)) for j in range(4)]) for i,v in enumerate(yb)],0); assert g.v<0; fv=[a.v for a in f]
    if S.rig: assert dl*100<arb('1e-20')
    Eyi=[Ei[1]-fv[0]*Ei[0],-fv[1]*Ei[0],Ei[2]*x32-fv[2]*Ei[0],Ei[3]*x32-fv[3]*Ei[0]]; F=[a+c-(b+d) for a,c,b,d in zip(yo,Eo,yi,Eyi)]
    Vi,Vo=si['V'],st['V']; T=[[-fv[0],1,0,0],[-fv[1],0,0,0],[-fv[2],0,x32,0],[-fv[3],0,0,x32]]; J=arb_mat(4,5)
    for j in range(3 if getattr(S,'seven',False) else 2):
        c=[sum((T[i][k]*Vi[k,j] for k in range(4)),arb(0)) for i in range(4)]
        if j==2: inf['kick']=[c[i]+arb(0,2*dl*sum((mag(f[i].d[k])*mag(c[k]) for k in range(4) if f[i].d[k] is not None),arb(0))) for i in range(4)]; continue
        for i in range(4): J[i,j]=-(c[i]+arb(0,2*dl*sum((mag(f[i].d[k])*mag(c[k]) for k in range(4) if f[i].d[k] is not None),arb(0))))
    for j in range(3):
        for i in range(4): J[i,j+2]=Vo[i,j]
    return F,J,inf
def sub(J,cols): return arb_mat(J.nrows(),len(cols),[J[i,j] for i in range(J.nrows()) for j in cols])

def kickconst(u,bx):   # (kappa_m,kappa_l): the core 0<x<x_c changes x^(3/2)(mu,lambda) at x_c by kappa x_c^(7/2)+O(x_c^(9/2)); also K0, c
    p=D(u[0]+arb(0,bx),[arb(1),None,None,None]); t=D(u[1]+arb(0,bx),[None,arb(1),None,None]); P,T4,Pr,Pg,lr=gas(p,t); rho=ex(lr); r1=rho*K.Cm; r2=r1*eps(lr,t)*K.Ce; ga=grads(p.v,t.v,P.v,Pr.v,Pg.v,kappa(lr.v,t.v),arb(1))[1]
    mu,la=r1*K.th,r2*K.th; one=lambda v,i:D(v,[arb(int(i==j)) for j in range(4)]); f,g=fin(one(p.v,0),one(t.v,1),one(mu.v,2),one(la.v,3),0,None,'A'); dy=[f[0].v,f[1].v]; dy+=[(q.d[0]*dy[0]+q.d[1]*dy[1])/5 for q in (r1,r2)]; gx=sum((g.d[i]*dy[i] for i in range(4)),arb(0)); K0=ga*(-f[0].v)*(-gx); B=arb(16)/105
    return -B*K0/4*r1.d[1],-B*K0/4*r2.d[1],K0,-gx,ga
def kickseries(S,r,X,u,box):   # solution x^(-1/2)alpha(x), x^(-3/2)beta(x) of the linearised radiative equations with beta(0)=kappa, at x=X
    N=S.N; A=[[None if q is None else pad(q,N+1) for q in F.d] for F in r['FD']]; km,kl,_,_,_=kickconst(u,mag(box[0])); sc=(X.log()*3/2).exp(); be=[[km/sc],[kl/sc]]; al=[[],[]]
    cv=lambda a,c,k:arb(0) if a is None or k<0 else sum((a[m]*c[k-m] for m in range(k+1) if k-m<len(c)),arb(0))
    for k in range(N+1):
        if k: 
            for i in(0,1): be[i].append(sum((cv(A[2+i][l],al[l],k-1) for l in(0,1)),arb(0))/(2*k))
        n=[X*(sum((cv(A[i][l],al[l],k-1) for l in(0,1)),arb(0))+sum((cv(A[i][2+l],be[l],k) for l in(0,1)),arb(0)))/(arb(2*k-1)/2) for i in(0,1)]
        for i in(0,1): al[i].append(n[i])
    w=[sum(a,arb(0)) for a in al+be]
    if S.rig:   # tail: coefficients of A bounded by Cauchy, |alpha_k| rho^k <= a_k by a majorant recursion
        Ad,rho=r['disc']; mx=lambda I,J:mag(max((Ad[i][j] for i in I for j in J),key=float))*2+arb('1e-30'); App,Apq,Aqp=mx((0,1),(0,1)),mx((0,1),(2,3)),mx((2,3),(0,1))
        sa=mag(sum((abs(al[i][k])*rho**k for i in(0,1) for k in range(N+1)),arb(0))); sb=mag(sum((abs(be[i][k])*rho**k for i in(0,1) for k in range(N+1)),arb(0))); t=arb(0)
        for k in range(N+1,4*N):
            b_=mag(rho*Aqp*sa/(2*k)); sb=mag(sb+b_); a_=mag(X*(rho*App*sa+Apq*sb)/(arb(2*k-1)/2)); sa=mag(sa+a_); t=mag(t+(a_+b_)/rho**k)
        et=arb(float((X*Apq*2/(rho*Aqp)).sqrt())); C=mag((X*rho*App+X*Apq/et+et*rho*Aqp/2)*2*(1+X*Apq/et)); gr=(1+C/(4*N-1))/rho; assert gr<1,('tail',gr); t=mag(t+(sa+et*sb)/rho**(4*N)/(1-gr)/(et if et<1 else arb(1))); w=[q+arb(0,t+mag(q)*arb('1e-40')) for q in w]; S.tail7=float(t)
    return w
