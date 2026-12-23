# Program A for Proposition 5.3 (case d3-half: spin 1/2, d=3, T=0).  Certifies B(r,y;eta,kappa,nu) >= s eta r(1-r) box by box in f=2r and y, in the interval arithmetic of interval.py.
# In the output n_0 >= s (S^2-m^2) stands for this inequality.  The code is the one of the paper "Bose-Einstein condensation of hard-core lattice bosons in three dimensions at every density"; the other cases are not used here.
# The supremum g over the occupation a is bounded by one tangent of the convex function h(a)=(a+z)rho(a): if q h'(a0)>=A then sup(A a-q h(a)) <= q(a0 h'(a0)-h(a0)).
# Uniform cells, bounds at the corners of the cells, singular corners of the zone by an integral over a ball.
# usage: cert_a_all.py [search] [case ...] ; search (floating point, no part of the proof) writes boxes_a_all.json
import json, math, os, sys, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from interval import *
CASES={'d3-half':(3,Fr(1,2),Fr(0),Fr(9,100)),'d2-one':(2,Fr(1),Fr(0),Fr(12,100)),'d3-one':(3,Fr(1),Fr(0),Fr(26,100)),'d3-half-T1':(3,Fr(1,2),Fr(1,5),Fr(2,100)),'d3-half-T2':(3,Fr(1,2),Fr(1,4),Fr(8,1000))}
def coef(d,S,th,b,w):                                                 # b=(f1,f2,y1,y2,neg), w=(scaled?,e,l,vt); all outputs are bounds valid on the whole box
    f1,f2,y1,y2,neg=b; sc,e,l,vt=w; K=16; k=np.arange(K); fa=I(f1)+(I(f2)-f1)*I(k/K); fb=I(f1)+(I(f2)-f1)*I((k+1)/K); fa=I(np.maximum(fa.l,f1),np.maximum(fa.h,f1)); fb=I(fb.l,np.minimum(fb.h,f2))
    fa=I(fa.l); fb=I(fb.h); th=iv(th); VT=I(vt); y2=0. if neg else y2  # pieces [fa,fb] overlap slightly, so they cover
    c3=lambda f:I(np.array([cbrt(float(x)).l for x in np.atleast_1d(f.l)]),np.array([cbrt(float(x)).h for x in np.atleast_1d(f.h)]))
    gof=2-(1-I(y2))*fa                                                # >= g/f, g=G/S^2
    if neg: r=c3(fa); gl=fa*(2-fa)-th*fa*r*r/(2*d)
    else: gl=fa*(2-fa)+I(y1)*fa*fa
    if neg: r=c3(fb); g2=fb*(2-fb)-th*fb*r*r/(2*d); gl=I(np.minimum(gl.l,g2.l))    # g is concave in f: the smaller end
    gl=gl.pos(); X=gof*gof*fb if S==Fr(1,2) else 4*fb                 # >= g^2/f or 4f
    al=2*gof+2*(1-fa)*(VT+I(y2)/VT)+X; rb=c3(fb) if d==3 else I(np.ones(K))
    if sc: al=(rb*al if d==3 else al)+(1-fa)*th/(d*VT)                # alpha/f^(2/d)
    else: al=fb*al+(1-fa)*th*(rb*rb if d==3 else 1.)/(d*VT)
    be=(4*(1-fa)*(1-fa)-gl*gl) if S==Fr(1,2) else 4-8*fa
    c=2*d*iv(S)*iv(S); al=float((c*float(al.h.max())).h); be=max(0.,float((c*max(float(be.h.max()),0.)).h)); z=max(0.,float((2*iv(S)*(1-I(f2))).l))
    LN={Fr(1,2):LN2,Fr(1):LN3}[S]; r2=cbrt(f2); T=th*iv(S)*iv(S)*f2/LN*(1. if sc else r2*r2); return al,be,z,(float(T.h) if th.h>0 else 0.),gl
def integral(d,b,w,al,be,z,T,N):                                       # upper bound of int g dp/(2 pi)^d
    f1,f2=b[:2]; sc,e,l,vt=w; 
    if sc:
        r2=cbrt(f2); r1=cbrt(f1) if f1>0 else I(0.); ph2=r2 if d==3 else I(f2).sqrt(); ph1=r1 if d==3 else I(f1).sqrt(); P2=ph2*ph2
        if not (d*e*P2).h<2 or not (e*P2).h<=1: return INF
        Th=float(acos1(d*e*P2).h)*(1+1e-13); assert Th<math.pi
    else: ph2=P2=I(1.); Th=None; ph1=I(1.)
    t=(PI if Th is None else I(Th))*I(np.arange(N+1.))/N; t=I(np.minimum(t.l,PI.h),np.minimum(t.h,PI.h)); u=omc(t); o=u/P2/d; u2=u*(2-u); sn=u2.pos()/P2
    ol=o.l[:-1]; oh=o.h[1:]; wl=np.minimum(sn.l[:-1],sn.l[1:]); wl[0]=0.
    if Th is None: wl[-1]=0.
    if sc: s=t/ph2; oh=(omc(I(np.minimum((s*ph1).h,PI.h)))/(ph1*ph1)/d).h[1:] if f1>0 else (s*s/(2*d)).h[1:]     # omega/f^(2/d) grows when f decreases: value at f1 for M
    H=(I(Th if Th else math.pi,Th if Th else up(math.pi))/N/ph2); vol=H/(2*PI)*2; V=vol*vol*(vol if d==3 else 1.)   # d s/(2 pi), factor 2 per axis for the sign
    # singular corner cells: w >= k|x|^2 on a cell of side H, k=sin^2(t_1)/t_1^2 (in scaled units), distance x from the corner
    k=float((sn[1]/(H*H)).l) if Th else float(min((sn[1]/(H*H)).l,(sn[N-1]/(H*H)).l)); tot=0.; W2=np.array([0.])
    def sup(A,q,M):                                                    # arrays, upper A>0, lower q>0, upper M: upper bound of sup_a
        c=np.sqrt(M/2); 
        if T==0.: a=A*M/(2*q)/(z+np.sqrt(z*z+3*A*M/(2*q)))*(1+1e-10); a_=I(a); Mi=I(M); kk=2*I(q)/Mi; ok=(kk*a_*(3*a_+2*z)).l>=A; return np.where(ok,(kk*a_*a_*(2*a_+z)).h,INF)
        lo=np.zeros_like(A); hi=np.sqrt(A/q)
        for _ in range(30): x=(lo+hi)/2; a=c*x+T*x*x; g=q*(x*x+2*x*(a+z)/(c+2*T*x))>A; hi=np.where(g,x,hi); lo=np.where(g,lo,x)
        x=I(hi*(1+1e-9)); C=(I(M)/2).sqrt(); a=C*x+T*(x*x); hp=x*x+2*x*(a+z)/(C+2*T*x); ok=(I(q)*hp).l>=A; return np.where(ok,(I(q)*(a*hp-(a+z)*x*x)).h,INF)
    ix=np.arange(N); cor=lambda i:(i==0)|((i==N-1)&(Th is None))
    rng=range(N) if d==3 else [None]
    for i in rng:
        if i is None: j,m=np.triu_indices(N); O=up(ol[j]+ol[m]); Oh=up(oh[j]+oh[m]); W=dn(wl[j]+wl[m]); Ol=dn(ol[j]+ol[m]); mu=np.where(j==m,1.,2.); sg=cor(j)&cor(m)
        else:
            if dn(3*ol[i])>=e: break
            j,m=np.triu_indices(N-i); j=j+i; m=m+i; Ol=dn(dn(ol[j]+ol[m])+ol[i]); Oh=up(up(oh[j]+oh[m])+oh[i]); W=dn(dn(wl[j]+wl[m])+wl[i]); mu=np.where((j==i)&(m==i),1.,np.where((j==i)|(j==m),3.,6.)); sg=cor(j)&cor(m)&cor(np.array(i))
        A=up(e-Ol); q=dn(l*W); M=up(al+up(be*Oh)); on=A>0; r=on&~sg
        if r.any(): assert q[r].min()>0; tot=float(up(tot+(I(float(np.sum(up(mu[r]*sup(A[r],q[r],M[r])))))*(1+1e-9)).h))         # sum of <=10^6 nonnegative terms: relative error <1e-9
        for c in np.nonzero(on&sg)[0]:                                 # int over the cell <= int over the ball sector of radius sqrt(d) H
            A_=I(A[c]); M_=I(M[c]); qq=I(l)*k; g1=2*A_/3*(A_*M_/(6*qq)).sqrt(); g2=A_*A_*T/(4*qq)
            av=g1*(3*PI/4)/H+g2*(PI/2)*I(3.).sqrt()/(H*H) if d==3 else g1*(PI/2)*I(2.).sqrt()/H
            assert d==3 or T==0.; tot=float(up(tot+(mu[c]*av).h))
    return float((I(tot)*V).h)
def lower(case,b,w,N):                                                # certified lower bound of n_0/(S^2-m^2) on the box
    d,S,th,tg=CASES[case]; sc,e,l,vt=w; f1,f2,y1,y2,neg=b; assert 0<e and l>0 and l*d<2 and 0<vt<=1 and (f1>0 or sc) and 0<=f1<f2<=1 and 0<=y1<=y2<=1
    al,be,z,T,gl=coef(d,S,th,b,w); J=integral(d,b,w,al,be,z,T,N)
    if not J<INF: return -9.
    J=I(J)/(iv(S)*iv(S)); F1=I(f1); F2=I(f2); lh=1-I(l)*d/2; T3=iv(th)/(2*d)
    if sc:
        yy=0. if neg else y1; g3=cbrt(f2) if d==3 else I(1.); F=2*I(e)-g3*(1-I(yy))-(T3 if neg else 0.)-I(l)*d/2*(2-(1-I(yy))*F1)-J; s=F/(2*I(e))
    else:
        assert e<=1; v=[]
        for f in (F1,F2):
            r=cbrt(float(f.l)); g=f*(2-f)+(-(T3*f*r*r) if neg else I(y1)*f*f); v.append((g*lh-(1-I(e))*2*f-J).l)             # concave in f
        s=I(min(v))/(I(e)*F2*(2-F2))
    return float(s.l) if s.l>0 else float(s.l)*1.
def cover(bx,neg):
    R=[(b[0],b[1],0.,1.) if neg else tuple(b[:4]) for b in bx if bool(b[4])==neg]; xs=sorted({x for r in R for x in r[:2]}); ys=sorted({x for r in R for x in r[2:]})
    return bool(R) and (xs[0],xs[-1],ys[0],ys[-1])==(0.,1.,0.,1.) and all(any(r[0]<=a and b<=r[1] and r[2]<=c and e<=r[3] for r in R) for a,b in zip(xs,xs[1:]) for c,e in zip(ys,ys[1:]))
def certify(case,D):
    d,S,th,tg=CASES[case]; ok=cover([x[0] for x in D],False) and (th==0 or cover([x[0] for x in D],True)); low=9.; bad=0
    red=cover([x[0] for x in D[1:]],False) and (th==0 or cover([x[0] for x in D[1:]],True))
    for b,w in D:
        for N in ((48,96,160,256) if d==3 else (200,600,1400)):
            s=lower(case,b,w,N)
            if s>=float(tg)*(1+1e-12): break
        else: bad+=1; print('   refused:',b,w,'%.4f'%s,flush=True)
        low=min(low,s)
    print('%s: d=%d S%s%s theta=%s: n_0 >= %s (S^2-m^2) %s, %d boxes, area covered %s (with one box removed: %s), smallest certified ratio %.4f'%(case,d,'=' if S==Fr(1,2) else '>=',S,th,float(tg),'PROVED' if ok and not bad else 'NOT PROVED',len(D),ok,red,math.floor(low*1e4)/1e4),flush=True)
    return ok and not bad and not red
def quick(case,b,w,N):                                                 # floating-point estimate, for the search only
    d,S,th,tg=CASES[case]; f1,f2,y1,y2,neg=b; sc,e,l,vt=w
    if l*d>=1.9 or e<=0 or vt<=.01 or vt>1: return -9
    if sc and (d*e*f2**(2/d)>=1.98 or e*f2**(2/d)>1): return -9
    if not sc and e>1: return -9
    al,be,z,T,gl=coef(d,S,th,b,w); ph=f2**(1/d) if sc else 1.; Th=math.acos(1-d*e*ph*ph) if sc else math.pi; t=(np.arange(N)+.5)*Th/N; o=(1-np.cos(t))/d/ph**2; sn=np.sin(t)**2/ph**2; h=Th/ph/N/math.pi
    if d==3: i,j,m=IDX.setdefault((3,N),tri(N)); O=o[i]+o[j]+o[m]; W=sn[i]+sn[j]+sn[m]; mu=np.where((i==j)&(j==m),1,np.where((i==j)|(j==m),3,6)); v=h**3
    else: j,m=IDX.setdefault((2,N),np.triu_indices(N)); O=o[j]+o[m]; W=sn[j]+sn[m]; mu=np.where(j==m,1,2); v=h*h
    r=e-O>0; A=(e-O)[r]; q=l*W[r]; M=al+be*O[r]; c=np.sqrt(M/2)
    if T==0: a=(-z+np.sqrt(z*z+3*A*M/(2*q)))/3; g=A*a-2*q/M*a*a*(a+z)
    else:
        lo=0*A; hi=np.sqrt(A/q)
        for _ in range(16): x=(lo+hi)/2; k=q*(x*x+2*x*(c*x+T*x*x+z)/(c+2*T*x))>A; hi=np.where(k,x,hi); lo=np.where(k,lo,x)
        a=c*x+T*x*x; g=A*a-q*(a+z)*x*x
    J=(g*mu[r]).sum()*v/float(S)**2; yy=0 if neg else y1; t3=float(th)/(2*d)
    if sc: return (2*e-(f2**(1/3) if d==3 else 1)*(1-yy)-(t3 if neg else 0)-l*d/2*(2-(1-yy)*f1)-J)/(2*e)
    return (min(f*(2-f)*(1-l*d/2)+((-t3*f**(5/3)) if neg else yy*f*f)*(1-l*d/2)-(1-e)*2*f for f in (f1,f2))-J)/(e*f2*(2-f2))
IDX={}
def tri(N): g=np.mgrid[0:N,0:N,0:N].reshape(3,-1); return tuple(g[:,(g[0]<=g[1])&(g[1]<=g[2])])
def search(case):
    d,S,th,tg=CASES[case]; rg=np.random.default_rng(3); N=(26 if th==0 else 40) if d==3 else 150; out=[]; tgt=float(tg)*1.12+.002 if th==0 else float(tg)*1.2+.012
    st=[(f1,f2,y1,y2,False) for f1,f2 in ((0.,.03125),(.03125,.125),(.125,.375),(.375,.75),(.75,1.)) for y1,y2 in ((0.,.125),(.125,.5),(.5,1.))]+([(f1,f2,0.,0.,True) for f1,f2 in ((0.,.03125),(.03125,.125),(.125,.375),(.375,.75),(.75,1.))] if th else [])
    warm={}
    while st:
        b=st.pop(); best=(-9,None); f1,f2,y1,y2,neg=b
        for sc in ((True,False) if f1>0 else (True,)):
            y=max(y2,.02); w=np.array([min(.9,.75) if not sc else min(1.,.62*2/d/f2**(2/d)),.12 if d==3 else .2,min(1.,max(.1,math.sqrt(y)))]); w0=warm.get((sc,))
            for w in ([w] if w0 is None else [w,w0]):
                v=quick(case,b,(sc,)+tuple(w),N); step=.35
                for _ in range(70):
                    n=w*np.exp(rg.normal(size=3)*step*(rg.random(3)<.6)); n[2]=min(n[2],1.); 
                    if not sc: n[0]=min(n[0],1.)
                    x=quick(case,b,(sc,)+tuple(n),N)
                    if x>v: v,w=x,n
                    else: step=max(step*.95,.03)
                if v>best[0]: best=(v,(sc,)+tuple(float('%.4g'%z) for z in w)); warm[(sc,)]=w
        if best[0]>tgt: out.append([list(b),list(best[1])])
        elif f2-f1<1/512 and y2-y1<1/256: print('stuck',b,best); return None
        elif not neg and (y2-y1)*max(1.,1.)>(f2-f1)*(.8 if f1>0 else 3): m=(y1+y2)/2; st+=[(f1,f2,y1,m,neg),(f1,f2,m,y2,neg)]
        else: m=(f1+f2)/2; st+=[(f1,m,y1,y2,neg),(m,f2,y1,y2,neg)]
    print('search',case,len(out),'boxes',flush=True); return out
if __name__=='__main__':
    t0=time.time(); P=sys.argv[1:]; fn=os.path.join(os.path.dirname(os.path.abspath(__file__)),'boxes_a_all.json'); D=json.load(open(fn)) if os.path.exists(fn) else {}
    if 'search' in P:
        P.remove('search')
        for c in P or CASES:
            r=search(c); print('time %.0f s'%(time.time()-t0),flush=True)
            if r: D[c]=r; json.dump(D,open(fn,'w'))
    else:
        r=[certify(c,D[c]) for c in (P or CASES)]; print('RESULT cert_a_all %s %s'%(' '.join(P or CASES),'OK' if all(r) else 'FAIL')); print('time %.0f s'%(time.time()-t0),file=sys.stderr); sys.exit(0 if all(r) else 1)
