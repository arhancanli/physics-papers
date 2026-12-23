"""Program A: interval arithmetic with outward rounding (numpy), mean value form, adaptive boxes.
usage: program_a.py certificates planar|layers [KAPPA ...]     the pointwise inequality of Lemma 2.1 (layers) or Lemma 2.2 (planar) for the certificates of all corners (of these kappa)
       program_a.py cells                                      exact energies of the crystals, comparison at the corners of every cell, covering of the regions
"""
import sys,os,json,time,numpy as np
from fractions import Fraction as Fr
np.seterr(all='raise',under='ignore')
dn=lambda x: np.nextafter(x,-np.inf); up=lambda x: np.nextafter(x,np.inf)
class I:
    __slots__=('l','h')
    def __init__(s,l,h=None): s.l=np.asarray(l,float); s.h=s.l if h is None else np.asarray(h,float)
    def __add__(s,o): return I(dn(s.l+o.l),up(s.h+o.h))
    def __neg__(s): return I(-s.h,-s.l)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o):
        a,b,c,d=s.l*o.l,s.l*o.h,s.h*o.l,s.h*o.h; return I(dn(np.minimum(np.minimum(a,b),np.minimum(c,d))),up(np.maximum(np.maximum(a,b),np.maximum(c,d))))
    def inv(s): assert (s.l>0).all(); return I(dn(1/s.h),up(1/s.l))
def con(x):   # rational -> interval
    x=Fr(x); f=float(x); return I(f if Fr(f)<=x else dn(f), f if Fr(f)>=x else up(f))
O=I(0.)
class D:      # value and two partial derivatives
    def __init__(s,v,a=O,b=O): s.v,s.a,s.b=v,a,b
    def __add__(s,o): return D(s.v+o.v,s.a+o.a,s.b+o.b)
    def __neg__(s): return D(-s.v,-s.a,-s.b)
    def __sub__(s,o): return s+(-o)
    def __mul__(s,o): return D(s.v*o.v,s.a*o.v+s.v*o.a,s.b*o.v+s.v*o.b)
    def inv(s): w=s.v.inv(); m=-(w*w); return D(w,m*s.a,m*s.b)
def K(x): return D(con(x))
def pw(x,n):
    L=[K(1)]; 
    for m in range(1,n+1):
        y=L[-1]*x
        if m%2==0: y=D(I(np.maximum(y.v.l,0.),y.v.h),y.a,y.b)      # even powers of a real number are >=0
        L.append(y)
    return L
class Cert:
    def __init__(s,C):
        s.m='2d' if C['b'] else '1d'; s.kap,s.t,s.c,s.mu,s.e0,s.sc=(Fr(C[x]) for x in ('kappa','t','c','mu','eps','s')); s.k=C['k']; s.e=s.e0*s.sc**2; s.bs=C['basis']; s.A=[Fr(x) for x in C['a']]
        s.B=[Fr(x) for x in C['b']] if C['b'] else None; s.s0=Fr(C['s0']) if C['b'] else None
    def series(s,co,chart,X,Y):
        # returns F, q F_q, (P^2 F_U) for F=sum co U^i P^(2j)/W^k. chart 1: X=U,Y=Q=P^2. chart 2: X=U,Y=1/Q. charts 3,4 (only F,qF_q): 3: X=1/U,Y=Q/U^2. 4: X=U/P=m, Y=1/P
        k=s.k; F=K(0);G=K(0);H=K(0); e=K(s.e)
        if chart==1:
            U,Q=pw(X,2*k),pw(Y,k); W=(K(1)+e*(U[2]+Q[1])).inv(); Wk=pw(W,k+1)
            for (i,j),a in zip(s.bs,co):
                if a==0: continue
                v=U[i]*Q[j]*Wk[k]*K(a); F=F+v; G=G+v*(K(j)-K(k)*e*Q[1]*W)
                H=H+K(a)*((K(i)*U[i-1]*Q[j+1]*Wk[k] if i else K(0))-K(2*k)*e*U[i+1]*Q[j+1]*Wk[k+1])
        elif chart==2:
            U,Z=pw(X,2*k),pw(Y,k); W=(Z[1]+e*(U[2]*Z[1]+K(1))).inv(); Wk=pw(W,k+1)
            for (i,j),a in zip(s.bs,co):
                if a==0: continue
                v=U[i]*Z[k-j]*Wk[k]*K(a); F=F+v; G=G+v*(K(j)-K(k)*e*W)
                H=H+K(a)*((K(i)*U[i-1]*Z[k-j-1]*Wk[k] if i else K(0))-K(2*k)*e*U[i+1]*Z[k-j]*Wk[k+1])
        else:   # W/rho^2-type normalisation; term degree n=i+2j<=2k-1
            if chart==3: V,M=pw(X,2*k),pw(Y,k); W=(V[2]+e*(K(1)+M[1])).inv(); rat=M[1]
            else: M,V=pw(X,2*k),pw(Y,2*k); W=(V[2]+e*(M[2]+K(1))).inv(); rat=K(1)
            Wk=pw(W,k+1)
            for (i,j),a in zip(s.bs,co):
                if a==0: continue
                v=(M[j] if chart==3 else M[i])*V[2*k-i-2*j]*Wk[k]*K(a); F=F+v; G=G+v*(K(j)-K(k)*e*rat*W)
        return F,G,H
    def sig(s,chart,X,Y): F,G,_=s.series(s.B,chart,X,Y); return K(s.s0)+F+G
    def T(s,chart,X,Y):
        sc=s.sc; f0,fq,fu=s.series(s.A,chart,X,Y); u=X*K(sc); u2=pw(u,2)[2]
        R=u2*K((s.kap+s.t)/2)-u2*u*K(Fr(1,6))+u2*u2*K(Fr(1,24))+u*K(s.mu)-K(s.c)+K(sc)*fu
        if s.m=='1d': x=K(s.kap)*u+f0+K(2)*fq; return R*K(2*s.kap)-x*x
        g0,gq,gu=s.series(s.B,chart,X,Y); h=K(sc/2)*gu; sg=K(s.s0)+g0+gq; x=K(s.kap)*u+f0+fq+h; y=fq-h; P1=K(s.kap)+sg; P2=-sg
        return K(2)*P1*P2*R-P2*x*x-P1*y*y
def prove(fn,box,name,mx=6000000):       # fn(D,D)->D ; positive on the box?
    a0,a1,b0,b1=[float(v) for v in box]; assert all(Fr(float(v))==Fr(v) for v in box); n0=16; gx=a0+(a1-a0)*np.arange(n0+1)/n0; gy=b0+(b1-b0)*np.arange(n0+1)/n0; gx[-1]=a1; gy[-1]=b1
    x0,y0=[v.ravel() for v in np.meshgrid(gx[:-1],gy[:-1])]; x1,y1=[v.ravel() for v in np.meshgrid(gx[1:],gy[1:])]; tot=0; low=np.inf; st=[(x0,x1,y0,y1)]
    while st:
        x0,x1,y0,y1=st.pop()
        if len(x0)>12000: h=len(x0)//2; st+=[(x0[:h],x1[:h],y0[:h],y1[:h]),(x0[h:],x1[h:],y0[h:],y1[h:])]; continue
        cx,cy=(x0+x1)/2,(y0+y1)/2; hx,hy=up(np.maximum(x1-cx,cx-x0)),up(np.maximum(y1-cy,cy-y0)); one=I(np.ones_like(cx)); z=I(np.zeros_like(cx))
        c=fn(D(I(cx),one,z),D(I(cy),z,one)).v; g=fn(D(I(x0,x1),one,z),D(I(y0,y1),z,one)); ga=np.maximum(abs(g.a.l),abs(g.a.h)); gb=np.maximum(abs(g.b.l),abs(g.b.h))
        ex,ey=up(ga*hx),up(gb*hy); lb=np.maximum(dn(dn(c.l-ex)-ey),g.v.l); ok=lb>0; tot+=len(cx); low=min(low,c.l.min())
        if (c.h<=0).any(): return False,'%s NEGATIVE at (%.4f,%.4f)'%(name,cx[c.h<=0][0],cy[c.h<=0][0])
        if tot>mx: return False,'%s too many boxes'%name
        if ok.all(): continue
        r=~ok; x0,x1,y0,y1,cx,cy,sx=x0[r],x1[r],y0[r],y1[r],cx[r],cy[r],(ex>=ey)[r]
        st.append((np.concatenate([x0,np.where(sx,cx,x0)]),np.concatenate([np.where(sx,cx,x1),x1]),np.concatenate([y0,np.where(sx,y0,cy)]),np.concatenate([np.where(sx,y1,cy),y1])))
    return True,'%s ok %d min %.1e'%(name,tot,low)
def sqrtup(x): 
    r=Fr(int(float(x)**.5*10**6)+2,10**6); assert r*r>=x; return r
def check(C,verbose=True):
    s=Cert(C); k=s.k; rh=sqrtup(1/s.e); sc=s.sc; b=lambda co,g: sum(abs(a)*g(i,j) for (i,j),a in zip(s.bs,co))
    out=[]; good=True
    if s.m=='2d':
        # range of sigma by samples, then proved with room
        gx,gy=np.meshgrid(np.linspace(-1,1,81),np.linspace(0,1,41)); w=np.concatenate([s.sig(1,D(I(gx.ravel()*4)),D(I(gy.ravel()*16))).v.l,s.sig(3,D(I(gx.ravel()/4)),D(I(gy.ravel()))).v.l,s.sig(4,D(I(gx.ravel())),D(I(gy.ravel()/4))).v.l])
        p1=Fr(int((float(s.kap)+w.min())*.6*1e5),10**5); p2=Fr(int(-w.max()*.6*1e5),10**5)
        if p1<=0 or p2<=0: return False,'sigma range'
        ch=[(1,(-4,4,0,16)),(3,(-.25,.25,0,1)),(4,(-1,1,0,.25))]
        for n,bx in ch:
            for nm,fn in (('P1',lambda X,Y: K(s.kap-p1)+s.sig(n,X,Y)),('P2',lambda X,Y: K(-p2)-s.sig(n,X,Y))): g,m=prove(fn,bx,nm+str(n)); good&=g; out.append(m)
        psu=b(s.B,lambda i,j: (i+2*k)*rh**(i+2*j+1))*sc/2; XX=b(s.A,lambda i,j:(1+j+k)*rh**(i+2*j))+psu; YY=b(s.A,lambda i,j:(j+k)*rh**(i+2*j))+psu
    else: p1=s.kap; p2=Fr(1); XX=b(s.A,lambda i,j:(1+2*j+2*k)*rh**(i+2*j)); YY=Fr(0)
    B1=b(s.A,lambda i,j:(i+2*k)*rh**(i+2*j+1))*sc
    # |u|>=u0: kap u^2/2+f-|mu||u|-c-B1-(kap|u|+XX)^2/(2p1)-YY^2/(2p2) > 0 : shift |u|=u0+s, all coefficients nonnegative
    co=[-s.c-B1-XX**2/(2*p1)-YY**2/(2*p2),-abs(s.mu)-s.kap*XX/p1,(s.kap+s.t)/2-s.kap**2/(2*p1),Fr(-1,6),Fr(1,24)]; U0=Fr(4)
    from math import comb
    while True:
        u0=U0*sc; sh=[sum(co[n]*comb(n,m)*u0**(n-m) for n in range(m,5)) for m in range(5)]
        if all(x>=0 for x in sh) and sh[0]>0: break
        U0+=1
    P0=4
    for n,bx in ((1,(-U0,U0,0,P0**2)),(2,(-U0,U0,0,Fr(1,P0**2)))): g,m=prove(lambda X,Y: s.T(n,X,Y),bx,'T'+str(n)); good&=g; out.append(m)
    return good,'u0=%s '%float(U0*sc)+'; '.join(out)

# ---- crystals: exact energies e = kappa*E1 + t*E2 - S3 + S4 by convolution of the integer coefficient table
def energy(T):
    c={tuple(h):int(v) for h,v in T['coef']}; D=int(T['den']); g=Fr(T['g']); assert (0,0,0) not in c and all(c.get(tuple(-x for x in h))==v for h,v in c.items())   # mean value zero, real
    e1=sum(Fr(v*v,D*D)*(g*sum(x*x for x in h)-1)**2 for h,v in c.items())/2; e2=sum(Fr(v*v,D*D) for v in c.values())/2; w={}
    for h,v in c.items():
        for k,x in c.items(): s=(h[0]+k[0],h[1]+k[1],h[2]+k[2]); w[s]=w.get(s,0)+v*x
    return e1,e2,Fr(sum(v*w.get(h,0) for h,v in c.items()),6*D**3),Fr(sum(v*v for v in w.values()),24*D**4)
def cover(cells,reg):      # the cells of each strip between neighbouring kappa are stacked: they share edges, and the outer edges are the boundary of the region
    ks=[v[0] for v in reg['lower']]; ok=ks==[v[0] for v in reg['upper']]; key=lambda x: Fr(x)
    for i,k in enumerate(ks):
        last=i==len(ks)-1
        if last and not reg['all_larger_kappa']: break
        S=[c for c in cells if c['all_larger_kappa']==last and {v[0] for v in c['corners']}==({k} if last else {k,ks[i+1]})]
        edge=lambda c,f: tuple(f((v[1] for v in c['corners'] if v[0]==q),key=key) for q in ([k] if last else [k,ks[i+1]]))
        S.sort(key=lambda c: [Fr(x) for x in edge(c,min)]+[Fr(x) for x in edge(c,max)]); lo=[tuple(reg[n][j][1] for j in ([i] if last else [i,i+1])) for n in ('lower','upper')]
        ok&=bool(S) and edge(S[0],min)==lo[0] and edge(S[-1],max)==lo[1] and all(edge(a,max)==edge(b,min) for a,b in zip(S,S[1:]))
    return ok
if __name__=='__main__':
    here=os.path.dirname(os.path.abspath(__file__)); load=lambda n: json.load(open(os.path.join(here,n+'.json'))); C=load('certificates'); al=True; what=sys.argv[1]
    if what=='certificates':
        fam,ks=sys.argv[2],sys.argv[3:]; n=0
        for c in C[fam]:
            if ks and c['kappa'] not in ks: continue
            t0=time.time(); g,m=check(c); al&=g; n+=1; print('corner kappa %s t %s c %s %s | %s'%(c['kappa'],c['t'],c['c'],'PROVED' if g else 'NOT PROVED',m),flush=True); print('  %.0f s'%(time.time()-t0),file=sys.stderr)
        print('RESULT program A certificates',fam,*ks,'%d corners'%n,'OK' if al and n else 'FAIL')
    else:
        X,cells,reg=load('crystals'),load('cells'),load('region'); c={(f,v['kappa'],v['t']):Fr(v['c']) for f in C for v in C[f]}
        for z in cells:
            e=energy(X[z['crystal']]); fam='planar' if z['theorem']=='A' else 'layers'; gap=min(c[fam,k,t]-(e[0]*Fr(k)+e[1]*Fr(t)-e[2]+e[3]) for k,t in z['corners']); g=gap>0 and (e[0]==0 or not z['all_larger_kappa']); al&=g
            print('crystal',z['crystal'],'E1 %s E2 %s S3 %s S4 %s'%e); print('  cell with %d corners: smallest c - e = %.3e %s'%(len(z['corners']),float(gap),'OK' if g else 'FAIL'))
        for th in 'AC': g=cover([z for z in cells if z['theorem']==th],reg[th]); al&=g; print('region of Theorem',th,'covered',g)
        print('RESULT program A cells','OK' if al else 'FAIL')
