# Program B, written separately from program A: ball arithmetic (Arb) for constants, tables and the last inequality; graded cells, Ewald splitting 3/2
# instead of 1, bounds of omega by local gradients, other coordinates for fcc and bcc, other boxes and other multipliers.
# usage: python cert_b.py [sq] [tri] [fcc] [bcc]
# Rounding of the arrays: every array is a sum of at most 200 products of numbers of modulus at most 50, so its absolute rounding error is far below
# ABS=1e-11, which is added on the safe side; sums over cells have nonnegative terms and get the factor 1+1e-9.
import sys,time
from math import sqrt
import numpy as np
from flint import arb,arb_mat,ctx
ctx.prec=160
ABS=1e-11; BIG=1+1e-9
Q=lambda a,b=1: arb(a)/arb(b); PI=arb.pi()
def above(x):
    v=float(x.upper()); v=v if arb(v)>=x else float(np.nextafter(v,np.inf)); assert arb(v)>=x; return v
def below(x): return -above(-x)
Hs=lambda r:-(r*r.log()+(1-r)*(1-r).log())
def root(x,P): return x.sqrt() if P==2 else (x.log()*2/3).exp()
class Temp:                                                           # T(r)=theta (2r)^(1/P)/(1+0.1 ln(1/2r)), increasing in r
    def __init__(s,num,den,P): s.th=Q(num,den); s.P=P
    def __call__(s,r): return s.th*root(2*r,s.P)/(1-(2*r).log()/10)

LAM=Q(3,2); SL=LAM.sqrt()
f0=lambda w:2*SL*(-PI*w*w/LAM).exp()-2*PI*w*(w*(PI/LAM).sqrt()).erfc()            # int_0^LAM u^(-1/2) exp(-pi w^2/u) du
f1=lambda w:-2*PI*(w*(PI/LAM).sqrt()).erfc()                                      # f', f'' and |f'''|
f2=lambda w:4*PI/SL*(-PI*w*w/LAM).exp()
f3=lambda w:8*PI*PI*w/(LAM*SL)*(-PI*w*w/LAM).exp()
g0=lambda q:SL*(-PI*LAM*q).exp()/(PI*q)+((PI*LAM*q).sqrt()).erfc()/(2*PI*q*q.sqrt())  # int_LAM^oo u^(1/2) exp(-pi q u) du
class Tab:                                                            # f on [0,5]: Taylor polynomial of degree 2 at the left node (upper bound, f'''<=0); minus max|f'''| h^3/6
    n=400
    def __init__(s):
        w=[Q(j,s.n) for j in range(5*s.n+2)]; s.c=np.array([[float(f(x).mid()) for x in w] for f in (f0,f1,f2)]); s.e=above(f3((LAM/(2*PI)).sqrt())/(6*s.n**3))+1e-14     # |f'''| is largest at w^2=LAM/2pi
        s.er=np.array([above(-f1(x)/(2*PI)) for x in w])              # erfc at the nodes
    def val(s,w): j=(np.minimum(w,5.)*s.n).astype(int); d=np.minimum(w,5.)-j/s.n; return s.c[0][j]+d*(s.c[1][j]+d*s.c[2][j]*.5)
    def up(s,w): return s.val(w)+1e-13
    def dn(s,w): return np.where(w<5,np.maximum(s.val(w)-s.e,0.),0.)
    def erfc_up(s,w): return s.er[(np.minimum(w,5.)*s.n*(1-1e-14)).astype(int)]

def trig(x,kmax):                                                     # cos and sin of 2 pi k x for doubles x (exact numbers), k=0..kmax
    return np.array([[[float((2*PI*arb(float(a))*k).cos().mid()),float((2*PI*arb(float(a))*k).sin().mid())] for a in x] for k in range(kmax+1)])

class Dipolar:
    P=2; r0=Q(5,10000)
    def __init__(s,skew,J=200,nro=90):
        # unit cell of area 1; |x|^2=c(i^2+skew ij+j^2), |m+u|^2=c(a^2-skew ab+b^2); cells: product of the graded intervals [a_j,a_j+1], a_j=(j/J)^2/2, half zone u1>0
        F=s.F=Tab(); c=arb(1) if not skew else 2/arb(3).sqrt(); cf=float(c.mid()); D=lambda a,b:cf*(a*a-skew*a*b+b*b); s.skew=skew
        X=[(i,j) for i in range(0,5) for j in range(-4,5) if (i,j)>(0,0) and i*i+skew*i*j+j*j<=9]; ga=[g0(c*(i*i+skew*i*j+j*j)) for i,j in X]; g=[float(x.mid()) for x in ga]
        M=[(a,b) for a in range(-6,7) for b in range(-6,7) if a*a-skew*a*b+b*b<26]
        s.z=2*PI*(-Q(2,3)*LAM*SL+2*sum(ga)+sum(f0((c*(a*a-skew*a*b+b*b)).sqrt()) for a,b in M))      # omitted terms: below 1e-12 in total, here and below, see ABS
        s.zT=s.z*(c*c.sqrt()); exact=4*arb(3)/2; zeta=lambda x,a:arb(x).zeta(a)
        th=(zeta(Q(3,2),Q(1,4))-zeta(Q(3,2),Q(3,4)))/8 if not skew else (zeta(Q(3,2),Q(1,3))-zeta(Q(3,2),Q(2,3)))/arb(27).sqrt(); s.zc=(4 if not skew else 6)*zeta(Q(3,2),arb(1))*th
        assert abs(float((s.zT-s.zc).mid()))<1e-13; s.zT=s.zc; s.z=s.zc/(c*c.sqrt()); zf=float(s.z.mid())
        a=(np.arange(J+1)/J)**2/2; ce=(a[1:]+a[:-1])/2; h=(a[1:]-a[:-1])/2+1e-16; y=np.concatenate([-ce[::-1],ce]); hy=np.concatenate([h[::-1],h]); t1,t2=trig(ce,4),trig(y,4)
        I1,I2=np.meshgrid(np.arange(J),np.arange(2*J),indexing='ij'); mid=(I1<3)&(I2>=J-3)&(I2<J+3); I1,I2=I1[~mid],I2[~mid]; U,W=ce[I1],y[I2]; h1,h2=h[I1],hy[I2]
        s.w=2*4*h1*h2*(1+1e-14); s.rad=np.sqrt(np.maximum(D(h1,h2),D(h1,-h2)))+1e-15       # radius of the cell in the metric |u|
        S1=np.zeros(len(U)); G=np.zeros(len(U)); s.near=[]
        for (i,j),gg in zip(X,g):
            C=t1[i,I1,0]*t2[abs(j),I2,0]-np.sign(j)*t1[i,I1,1]*t2[abs(j),I2,1]; Z=t1[i,I1,1]*t2[abs(j),I2,0]+np.sign(j)*t1[i,I1,0]*t2[abs(j),I2,1]; n=sqrt(cf*(i*i+skew*i*j+j*j)); dl=2*np.pi*n*s.rad
            S1+=2*gg*(1-C); G+=2*gg*2*np.pi*n*np.minimum(1,abs(Z)+dl)
        fm=0.
        for a_,b_ in M:
            d=np.sqrt(D(a_+U,b_+W)); low=np.maximum(d-s.rad-1e-13,0); fm+=float(f0((c*(a_*a_-skew*a_*b_+b_*b_)).sqrt()).mid()); S1-=F.up(d); G+=2*np.pi*F.erfc_up(low); s.near.append(low)
        s.om=(2*np.pi*(S1+fm-G*s.rad)-ABS)/zf-ABS; assert s.om.min()>0; s.v=np.sqrt(D(U,W))+s.rad+1e-13
        s.ommax=float(((2*np.pi*(S1+fm+G*s.rad)+1e-5)/zf).max())      # 1e-5: more than 100 times the gap between the two bounds of f
        u0=max(D(a[3],a[3]),D(a[3],-a[3]))**.5*(1+1e-12); s.u0=u0; u=arb(u0); far=[(c*(p*p-skew*p*q+q*q)).sqrt() for p,q in M if (p,q)!=(0,0)]; s.far=far    # disc around the central square
        s.k0=below(2*PI*((2*SL-f0(u))/u-u/2*(sum(f2(x-u) for x in far)+Q(1,10**9)))/s.z)
        s.ro=np.geomspace(.003,s.v.max()+1e-9,nro); G2=above(2*PI*PI*sum(x*c*(i*i+skew*i*j+j*j) for x,(i,j) in zip(ga,X))); G0=above(4*sum(ga)); s.L=np.empty((nro,len(U))); s.L0=np.empty(nro)
        nr=[(q,F.up(q)) for q in s.near if q.min()<2.7]; rest=sum(F.up(q) for q in s.near if q.min()>=2.7); fl=np.array([below(x-u) for x in far]); s.near=None
        for k,r in enumerate(s.ro):
            t=rest+min(G2*r*r,G0)
            for q,fq in nr: t=t+(fq-F.dn(np.sqrt(q*q+r*r)+1e-13))
            s.L[k]=2*np.pi*t/zf+ABS*10; s.L0[k]=2*np.pi*(2*float(SL.mid())-F.dn(np.array([r+1e-13]))[0]+min(G2*r*r,G0)+np.sum(F.up(fl)-F.dn(np.sqrt(fl*fl+r*r)+1e-13)))/zf+ABS*10
        s.pos=np.minimum(np.searchsorted(s.ro,s.v),nro-1); s.half=None; s.i1=above(2*PI*u/arb(s.k0)); s.i2=above(4*PI/3*u*u.sqrt()/arb(s.k0).sqrt()); s.vol=above(PI*u*u)
    def count(s,e0):
        # all cells with omega<=e0 lie in the disc |u|<=u1; there omega>=k|u| by the formula for the central disc
        u=arb(max([s.u0]+list(s.v[s.om<=e0]))); k=2*PI*((2*SL-f0(u))/u-u/2*(sum(f2(x-u) for x in s.far)+Q(1,10**9)))/s.z; assert k>0; return PI/k**2

class Neighbours:                                                     # p=2 pi u with graded product cells; roots of A_3 for fcc
    P=1.5; r0=Q(2,1000)
    BONDS={'fcc':[(1,0,0),(0,1,0),(0,0,1),(1,1,0),(0,1,1),(1,1,1)],'bcc':[(1,0,0),(0,1,0),(0,0,1),(1,1,-1)]}; EIG={'fcc':Q(117,100),'bcc':Q(1)}
    def __init__(s,nm,J=40):
        v=np.array(s.BONDS[nm]); b=len(v); s.b=b; s.z=s.zT=arb(2*b); a=(np.arange(J+1)/J)**1.6/2; ce=(a[1:]+a[:-1])/2; h=(a[1:]-a[:-1])/2+1e-16; y=np.concatenate([-ce[::-1],ce]); hy=np.concatenate([h[::-1],h])
        E1=trig(ce,1)[1]; E2=trig(y,1)[1]; e1=E1[:,0]+1j*E1[:,1]; e2=E2[:,0]+1j*E2[:,1]; I=np.meshgrid(np.arange(J),np.arange(2*J),np.arange(2*J),indexing='ij'); cen=(I[0]<3)&(abs(I[1]-J+.5)<3)&(abs(I[2]-J+.5)<3); I=[x[~cen] for x in I]
        e=[e1[I[0]],e2[I[1]],e2[I[2]]]; H=np.array([h[I[0]],hy[I[1]],hy[I[2]]])*2*np.pi*(1+1e-14); s.w=2*8*H.prod(0)/(2*np.pi)**3*(1+1e-13); S=np.zeros(len(I[0])); gr=np.zeros((3,len(I[0]))); rm=np.zeros(len(I[0])); cb=np.zeros(len(I[0]))
        for q in v:
            x=np.ones(len(I[0]),complex)
            for k in range(3): x=x if q[k]==0 else x*(e[k] if q[k]>0 else e[k].conj())
            dl=np.abs(q)@H; S+=1-x.real; gr+=np.outer(q,x.imag); rm+=dl*dl/2; cb+=np.minimum(1,np.abs(x.real)+dl*np.minimum(1,np.abs(x.imag)+dl))
        sl=(np.abs(gr)*H).sum(0)/b+ABS/10; u=(S-rm)/b-ABS/10; s.om=np.concatenate([u-sl,u+sl]); s.cb=cb/b+ABS; s.half=len(u); assert s.om.min()>0
        M=arb_mat([[int(x) for x in row] for row in (v.T@v)]); mu=s.EIG[nm]; low=M-arb_mat(3,3,[mu if i==j else 0 for i in range(3) for j in range(3)])
        minors=[low[0,0],low[0,0]*low[1,1]-low[0,1]*low[1,0],low.det()]; assert nm=='bcc' or all(x>0 for x in minors); s.det=M.det()/s.z**3    # bcc: V^T V=1+(vector)(vector)^T
        t=PI*Q(3*float(2*a[3])); lam=mu/s.z*(1-t*t/12); R=arb(3).sqrt()*PI*arb(float(2*a[3])); s.i1=above(R/(2*PI**2*lam)); s.i2=above(R*R/(4*PI**2*lam.sqrt())); s.vol=above(arb(float(2*a[3]))**3)*(1+1e-14)
    def count(s,e0):
        x=1-arb(e0)*s.b; t=x.acos(); assert x>0 and 3*t<2*PI-t; k=1-t*t/12; return 4*PI/3/(8*PI**3)/s.det.sqrt()/(k*k.sqrt())

LIST=(.06,.12,.2,.32,.5,.75,1.)
def prove(S,x,s,T,etas,steps=3,enough=1e-4):
    """x=(r1,r2,w1,w2); s=(numerator,denominator) of the constant; returns a certified lower bound of (left-right)/(eta r)"""
    r1,r2,w1,w2=x; a1,a2=arb(r1),arb(r2); si=Q(*s); dip=S.half is None; yt=arb(min(1.,w2)); Th=T(a2)/S.zT; th=above(Th); ent=Hs(a1)/a1; E=above(a2*(1-a2*(1-yt))); lo=below(1-2*a2); hi=above(1-2*a1)
    base=above(1/(si*(1-a2)) if dip else (1-a1*(1-yt))/(si*(1-a2))); M0=above(arb(E)*2+4*arb(E)*(a2 if dip else arb(E))+arb(hi)*a2*(1+arb(w2)))
    m0=above((arb(base)*M0).sqrt()*arb(S.i2)/2+arb(hi)*arb(base).sqrt()*arb(S.vol)/2+Th*arb(base)*arb(S.i1)); gam=np.full(len(S.om),base); top=-9.
    lin=4*r2*E if dip else 4*E*E*np.concatenate([S.cb,S.cb]); w=S.w if dip else np.concatenate([S.w,S.w])/2
    for k in range((steps if dip else 0)+1):
        a=np.full(len(S.om),np.inf)
        for v in LIST:
            b=np.sqrt(gam*((2*E+lin+hi*r2*(v+w2/v))/S.om+hi*hi))
            if not dip: t=b[:S.half]+b[S.half:]<a[:S.half]+a[S.half:]; t=np.concatenate([t,t]); a=np.where(t,b,a)
            else: a=np.minimum(a,b)
        a=(.5*np.maximum(a*(1+1e-13)-lo,0)+th*gam/S.om)*(1+1e-13); aw=a*w
        for e in etas:
            left=arb(e)*(1-si*(1-a1))-a2-Th*ent+a1*arb(w1); right=(arb(float(np.maximum(e-S.om,0)@aw))*BIG+arb(e)*m0)/a1; top=max(top,below((left-right)/arb(e)))
        if k==steps or top>enough or not dip: break
        mass=above(a2*(1-si*(1-a2))); X=np.empty(len(S.ro))
        for i in range(len(X)):
            q=S.L0[i]; X[i]=min(p*q*mass+float(np.maximum(S.L[i]-p*q,0)@aw)*BIG+m0*q*(1-p)*(1+1e-13) for p in (.03,.065,.1,.14,.2,.27,.35,.45,.6,1.))*(1+1e-12)
        gam=np.minimum(base,(1+X[S.pos]/(below(si*(1-a2)*a1)*S.om))*(1+1e-13))
    return top
def tiny(S,T,s,e0s):
    r0=S.r0; P=arb(S.P); pw=lambda x,a:(x.log()*a).exp(); q=T.th/S.zT*pw(arb(2),1/P); mb=10*q; si=Q(*s); D0=1/(si*(1-r0)); C0=(D0.sqrt()-1)/2+r0; best=(-9.,0)
    for e0 in e0s:
        n=S.count(e0)
        for j in range(5,45):
            c=Q(j,14)
            if not c*pw(r0,1/P)<e0: break
            R=n*P*(C0*pw(c,P+1)/(P*(P+1))+(D0*((4+4*r0)*pw(r0,1-1/P)+mb)).sqrt()/2*pw(c,P+Q(1,2))/((P-Q(1,2))*(P+Q(1,2)))+q*D0*pw(c,P)/((P-1)*P)); best=max(best,(below(c*(1-si)-pw(r0,1-1/P)-mb-R),j/14))
    return best
CASE={'sq':((4,10),(1,4),lambda:Dipolar(0)),'tri':((5,10),(1,4),lambda:Dipolar(1)),'fcc':((12,100),(3,10),lambda:Neighbours('fcc')),'bcc':((3,100),(3,10),lambda:Neighbours('bcc',48))}
def main(nm):
    t0=time.time(); th,s,mk=CASE[nm]; S=mk(); T=Temp(*th,S.P); r0=below(S.r0); dip=S.half is None; print('START B',nm,'cells',len(S.w),'z=%s'%S.zT.str(15),'smallest omega bound %.2e'%S.om.min(),flush=True)
    et=[float(x) for x in np.concatenate([np.geomspace(.008,.22,18),np.arange(.26,1.36,.055)])]; N=60; ed=[r0*(.5/r0)**(1-(1-i/N)**1.35) for i in range(N+1)]; ed[0]=r0; ed[-1]=.5; out=[]; tops={}; fail=None
    for a,b in zip(ed[:-1],ed[1:]):
        wm=above(1+T(arb(b))/S.zT*Hs(arb(a))/arb(a)**2); st=[(a,b,0.,.04),(a,b,.04,.13),(a,b,.13,.35),(a,b,.35,.7),(a,b,.7,wm)]
        while st and fail is None:
            x=st.pop(); m=prove(S,x,s,T,et,enough=1e-4)
            if m>(1e-4 if dip else 2e-5): out.append((*x,m)); continue
            if x[1]-x[0]<4e-4 and x[3]-x[2]<1e-3: fail=(x,m); break
            if (x[1]-x[0])/x[0]>.3*(x[3]-x[2]): q=.5*(x[0]+x[1]); st+=[(x[0],q,x[2],x[3]),(q,x[1],x[2],x[3])]
            else: q=.5*(x[2]+x[3]); st+=[(x[0],x[1],x[2],q),(x[0],x[1],q,x[3])]
    # area of the boxes = area of the region, in exact arithmetic (the boxes are parts of disjoint strips, so equality means that nothing is missing)
    from fractions import Fraction as Fr
    area=sum((Fr(b[1])-Fr(b[0]))*(Fr(b[3])-Fr(b[2])) for b in out); want=sum((Fr(b)-Fr(a))*Fr(above(1+T(arb(b))/S.zT*Hs(arb(a))/arb(a)**2)) for a,b in zip(ed[:-1],ed[1:])); cov=area==want
    sm=tiny(S,T,s,(.03,.06,.075)); e=[r0*(.5/r0)**(i/900) for i in range(901)]; e[0]=r0; e[-1]=.5; tm=max(above(T(arb(q))/S.zT*Hs(arb(p))/arb(p)) for p,q in zip(e[:-1],e[1:])); om=S.ommax if dip else 0.; ok=fail is None and cov and sm[0]>0 and tm<.07 and om<1.35
    print('B %s: tau/(z r) <= %.4f%s'%(nm,tm,', omega <= %.4f'%om if dip else ''))
    print('B %s: T<=%g f^(1/%g)/(1+0.1 ln(1/f)): n_0 >= %g rho(1-rho) %s, %d boxes, area covered %s, smallest margin %.2e; all r<=%g at once: margin %.3f with c=%.2f; %d s'%(nm,th[0]/th[1],S.P,s[0]/s[1],'PROVED' if ok else 'NOT PROVED %s'%(fail,),len(out),cov,min([b[4] for b in out] or [-9]),float(S.r0.mid()),*sm,time.time()-t0),flush=True); return ok
if __name__=='__main__':
    todo=sys.argv[1:] or ['sq','tri','fcc','bcc']; good=True
    for nm in todo:
        good&=main(nm)
    print('RESULT B',' '.join(todo),'OK' if good else 'FAIL'); sys.exit(0 if good else 1)
