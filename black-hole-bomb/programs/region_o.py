#!/usr/bin/env python3
"""Region program O (ordinary differential equation; no continued fraction, no ball library), l=m=1.
zeta=(r-r+)/(r+-r-), p=zeta(1+zeta)dR/dzeta, zeta(1+zeta)dp/dzeta=-U R, U a quartic in zeta.
Horizon: Frobenius series at zeta=0. Infinity: invariant disc for the logarithmic derivative (Riccati). In between: Taylor
transition matrices (determinant 1). Matching: W = p_H/R_H - p_inf/R_inf at the best grid point.
Coordinates t=a/(1+b)=2 Om, s=mu/(m Om); a=2t/(1+t^2), b=(1-t^2)/(1+t^2), r+=2/(1+t^2).
Arithmetic: numpy double precision, vectorised over cells; first-order models c+l1x1+l2x2+l3x3+error, complex |x_i|<=1, with a
bound e for truncation and rounding (error of a complex product <=3u, of a sum <=u; EPS=2e-15 > 10u is charged on every operation).
usage: region_o.py WORKDIR SECONDS   covers t in [0.1,0.956], s in [0.05,1.05] by 40 strips, resumes
Every strip: Re w*/Om < 1 in the bottom row, > 1 in the top row, positive slope wherever the ratio may be 1"""
import numpy as np, sys, json, time, os
EPS=2e-15; F1=1+1e-13
np.seterr(all='ignore')
class V:
    __slots__=('c','l','e','A')
    def __init__(s,c,l,e): s.c=c; s.l=l; s.e=e; s.A=None
    def L(s):
        if s.A is None: s.A=(np.abs(s.l[0])+np.abs(s.l[1])+np.abs(s.l[2]))*F1
        return s.A
    def up(s): return (np.abs(s.c)+s.L()+s.e)*F1
    def __add__(s,o):
        if not isinstance(o,V): c=s.c+o; return V(c,s.l,(s.e+EPS*(np.abs(s.c)+np.abs(o)))*F1)
        c=s.c+o.c; l=s.l+o.l; return V(c,l,(s.e+o.e+EPS*(np.abs(s.c)+np.abs(o.c)+s.L()+o.L()))*F1)
    __radd__=__add__
    def __neg__(s): return V(-s.c,-s.l,s.e)
    def __sub__(s,o): return s+(-o)
    def __rsub__(s,o): return (-s)+o
    def __mul__(s,o):
        if not isinstance(o,V):                      # scalar or per-cell array, itself allowed a relative error 4u
            q=np.abs(o); return V(s.c*o,s.l*o,(s.e*q+EPS*q*(np.abs(s.c)+s.L()))*F1)
        c,d=np.abs(s.c),np.abs(o.c); a,b=s.L(),o.L()
        return V(s.c*o.c,s.c*o.l+o.c*s.l,((c+a)*o.e+(d+b)*s.e+s.e*o.e+a*b+EPS*(c+a)*(d+b))*F1)
    __rmul__=__mul__
    def inv(s):
        n=s.c.real**2+s.c.imag**2; i=np.conj(s.c)/n; q=-i*i; X=(s.L()+s.e)*F1; m=np.abs(s.c)/F1; g=np.where(m>X,m-X,np.nan)
        return V(i,q*s.l,(s.e/(m*m)+X*X/(m*m*g)+EPS*(1/m+s.L()/(m*m)))*F1)
    def sqrt(s):
        r=np.sqrt(s.c); q=.5/r; m=np.abs(s.c)/F1; y=(s.L()+s.e)/m*F1; y=np.where((y<.9)&(s.c.real>0),y,np.nan); R=np.abs(r)
        return V(r,q*s.l,(s.e*np.abs(q)+R*y*y/(8*(1-y))+EPS*(R+np.abs(q)*s.L()))*F1)
    def relo(s): return s.c.real-(s.L()+s.e)*F1-EPS*np.abs(s.c)
def var(c,i,h):
    c=np.asarray(c,dtype=complex); l=np.zeros((3,)+c.shape,complex); l[i]=h; return V(c,l,np.zeros(c.shape))
def const(c,M): return V(np.full(M,c,complex),np.zeros((3,M),complex),np.zeros(M))
def moeb(A,B,Dd,v):
    """(C+D v)/(A+B v) with A D-B C=1, written D/B-1/(B(A+B v)); the error disc of v is mapped exactly: factor 1/|den|^2"""
    v0=V(v.c,v.l,0*v.e); den=A+B*v0; o=Dd*B.inv()-(B*den).inv(); dl=(np.abs(den.c)/F1-den.L()-den.e)/F1; g=dl-B.up()*v.e*F1; g=np.where((dl>0)&(g>0),g,np.nan)
    return V(o.c,o.l,(o.e+v.e/(dl*g)*F1)*F1)
def poly(cf,mu,t):
    """nu_G(mu,t)=sum cf[i][j] mu^(2i) t^j"""
    m2=mu*mu; out=None
    for row in reversed(cf):
        r=None
        for q in reversed(row): r=(r*t+q) if r is not None else const(q,len(t.c))
        out=(out*m2+r) if out is not None else r
    return out
def model(t0,s0,H1,H2,rho,nu,m=1,NF=26,NT=17,decay=8.):
    """nu: coefficient table (centre nu_G) or an array of centres. Returns q (min over match points), ratio model, W data."""
    M=len(t0); t=var(t0,0,H1); s=var(s0,1,H2); t2=t*t; i1=(1+t2).inv(); a=2*t*i1; b=(1-t2)*i1; rp=2*i1; mu=(m*.5)*(s*t); d=2*b
    base=poly(nu,mu,t) if isinstance(nu,list) else V(np.asarray(nu,complex),np.zeros((3,M),complex),np.zeros(M))
    x3=np.zeros((3,M),complex); x3[2]=rho; n=V(base.c,base.l+x3,base.e+EPS*rho)
    kap=2*mu*(n+(n*n+8*(mu*mu)).sqrt()).inv(); k=kap*mu; ratio=s*(1-kap*kap).sqrt(); w=(m*.5)*(ratio*t)
    sg=m*(t*(ratio-1)*(1-t2).inv()); a2=a*a; mu2=mu*mu; w2=w*w; k2=k*k
    # spheroidal eigenvalue: second order in C=a^2 k^2 with remainder (Schur complement; next level m+2, gap 4m+6)
    C=a2*k2; Cu=C.up(); be2=((m+1)**2-m*m)/(4*(m+1)**2-1)*((m+2)**2-m*m)/(4*(m+2)**2-1); G=4*m+6
    ok=Cu<.5; Lam=m*(m+1)+C*(1/(2*m+3))-(C*C)*(be2/G); Lam=V(Lam.c,Lam.l,(Lam.e+Cu**3*be2/G*2/(G-2*Cu))*F1)
    E=mu2*rp*rp+Lam+a2*w2-(2*m)*(a*w); rw=rp*w; dw=d*w; mrd=mu2*rp*d
    U=[sg*sg,4*(rw*sg)-E,4*(rw*rw)+2*(dw*sg)-E-2*mrd,4*(rw*dw)-2*mrd-mu2*d*d,-(k2*d*d)]
    I=1j; S=sg.up(); si=np.abs(sg.c.imag)+sg.L()+sg.e
    # horizon series, zeta1=0.2
    z1=.2; X=.3; g=[const(1,M)]; p=[-I*sg]; es=lambda j:j-I*sg; Uu=[u.up() for u in U]
    sR,sP=g[0],p[0]
    for j in range(1,NF+1):
        e1=es(j-1); q=es(j)*(e1*g[j-1])+e1*p[j-1]
        for i in range(1,min(4,j)+1): q=q+U[i]*g[j-i]
        gn=-(q*((j-2*I*sg)*j).inv()); g.append(gn); p.append(es(j)*gn+e1*g[j-1]); sR=sR+gn*z1**j; sP=sP+p[j]*z1**j
    N=NF+1; f=(1+S/N)**2; ok&=((2*f*X+f*X*X+sum(Uu[i]*X**i for i in range(1,5))/N**2)/(1-2*si/N)<.999)&(2*si<N)
    Gm=np.max([g[j].up()*X**j for j in range(NF-3,NF+1)],axis=0); y=z1/X; tR=Gm*y**N/(1-y); tP=2*Gm*y**N*((N+S)/(1-y)+y/(1-y)**2)
    vH=V(sP.c,sP.l,(sP.e+tP)*F1)*V(sR.c,sR.l,(sR.e+tR)*F1).inv()
    # grid
    k0=np.abs(k.c); d0=np.abs(d.c); Z0=(decay/k0+14.)/d0; J=int(np.ceil(np.max(np.log(Z0/z1))/np.log(1.2))); gr=(Z0/z1)**(1./J)
    z=[np.full(M,z1)]+[z1*gr**j for j in range(1,J+1)]
    # infinity: w=R'/R-(-k+c/r) stays in |w|<=eta/|r|^2 for all zeta>=Z0 (outward flow on the boundary)
    c=n-1; r0=rp+d*z[J]; rl=np.abs(r0.c)/F1-r0.L()-r0.e; cc=c*c-c; kc=k*c; f2=4+2*a2; LL=a2*w2+Lam
    S2=C-Lam+4*k2+8*kc+c*c+c+6*k
    S1=2*LL-(4*m)*(a*w)-4*C-2*(kc*f2)-4*cc-k*f2-6*c
    S0=w2*a2*a2+(m*m)*a2-a2*LL+a2*C+8*(a2*kc)+f2*cc+2*(a2*k)+f2*c
    Sm=-2*(kc*a2*a2)-4*(a2*cc)-2*(a2*c); Sn=a2*a2*cc; au=a2.up(); low=1-2/rl-au/rl**2
    Sb=(S2.up()+S1.up()/rl+S0.up()/rl**2+Sm.up()/rl**3+Sn.up()/rl**4)/low**2*F1
    K=(d*k).relo()/d.up()/F1; den=2*K-2*c.up()/rl-2/rl*(1+1/rl)/low; eta=Sb/(den*.9)*F1; ok&=(den>0)&(low>0)&(eta/rl**2<.1*den)&(rl>8)
    v0=-k+c*r0.inv(); v0=V(v0.c,v0.l,(v0.e+eta/rl**2)*F1); vI=d*v0*(z[J]*(1+z[J]))
    # transition matrices, forward horizon branch
    T=[]; VH=[vH]; th=.62
    bino=[[1,1,1,1,1],[0,1,2,3,4],[0,0,1,3,6],[0,0,0,1,4],[0,0,0,0,1]]
    for j in range(J):
        zj=z[j]; h=z[j+1]-zj; q0=zj*(1+zj); hq=h/q0; a1=hq*(1+2*zj); a3=hq*h
        Wc=[]
        for i in range(5):
            q=None
            for l_ in range(4,i-1,-1): q=(q*zj+U[l_]*bino[i][l_]) if q is not None else U[l_]*bino[i][l_]
            Wc.append(q*(h**i))
        Wu=sum(Wc[i].up()*th**-i for i in range(5)); ka=np.sqrt(Wu); ok&=(hq*ka/(NT+1)+a1+a3/th)*F1<th
        cols=[]
        for c0 in (0,1):
            zero=const(0,M); R=[const(1-c0,M)]; P=[const(c0,M)*ka]
            for q in range(NT):
                r1=P[q]*hq; p1=-(Wc[0]*R[q])
                for i in range(1,min(4,q)+1): p1=p1-Wc[i]*R[q-i]
                p1=p1*hq
                if q>=1: r1=r1-R[q]*(a1*q); p1=p1-P[q]*(a1*q)
                if q>=2: r1=r1-R[q-1]*(a3*(q-1)); p1=p1-P[q-1]*(a3*(q-1))
                R.append(r1*(1./(q+1))); P.append(p1*(1./(q+1)))
            Gm=np.max([np.maximum(R[q].up(),P[q].up()/ka)*th**-q for q in range(NT-4,NT+1)],axis=0)*F1; tail=Gm*th**(NT+1)/(1-th)*F1
            sR,sP=R[NT],P[NT]
            for q in range(NT-1,-1,-1): sR=sR+R[q]; sP=sP+P[q]
            cols.append((V(sR.c,sR.l,sR.e+tail),V(sP.c,sP.l,(sP.e+tail*ka)*F1)))
        (T00,T10),(T01,T11)=cols; ik=1/ka            # second column for p=ka: divide
        T01,T11=T01*ik,T11*ik; T.append((T00,T01,T10,T11))
        v=VH[-1]; VH.append(moeb(T00,T01,T11,v))
    best=np.full(M,np.inf); bj=np.zeros(M,int); st=np.zeros(M,complex); parts=np.zeros((4,M)); sl=np.zeros((2,M),complex)
    for j in range(J,-1,-1):
        W=VH[j]-vI; l3=np.abs(W.l[2])/F1; q=(np.abs(W.c)+np.abs(W.l[0])+np.abs(W.l[1])+W.e)/l3*F1; b_=q<best
        best=np.where(b_,q,best); bj=np.where(b_,j,bj); st=np.where(b_,-W.c/W.l[2]*rho,st); sl=np.where(b_,-W.l[:2]/W.l[2]*rho,sl)
        parts=np.where(b_,np.array([np.abs(W.c),np.abs(W.l[0]),np.abs(W.l[1]),W.e])/l3,parts)
        if j: T00,T01,T10,T11=T[j-1]; vI=moeb(T11,-T01,T00,vI)
    best=np.where(ok&np.isfinite(best),best,np.inf)
    return dict(q=best,j=bj,J=J,step=st,parts=parts,ratio=ratio,nu=n,kap=kap,k=k,w=w,mu=mu,t=t,slope=sl)
def newton(t0,s0,nu0,m=1,it=7,**kw):
    nu=np.array(nu0,complex)
    for _ in range(it):
        o=model(t0,s0,0*t0,0*t0,1e-6,nu,m,**kw); st=o['step']; st=np.where(np.isfinite(st),st,0); nu=nu+st*np.minimum(1,.15/np.maximum(np.abs(st),1e-30))
    return nu,o
TMIN,TMAX,SMIN,SMAX,NS=.1,.956,.05,1.05,40; RHO=.05; m=1; DATA=os.path.join(os.path.dirname(os.path.abspath(__file__)),'data')
lam=lambda t:np.log(t/np.sqrt(1-t*t)); tof=lambda x:np.exp(x)/np.sqrt(1+np.exp(2*x)); EDG=np.linspace(lam(TMIN),lam(TMAX),NS+1)
def nf(t,s): return int(max(26,7*np.max(t*abs(1-s)/(1-t*t))+14))
def nu_ref(cf,mu,t): return sum(q*mu**(2*i)*t**j for i,r in enumerate(cf) for j,q in enumerate(r))
def cells(tl,th,sl,sh,cf,rho,**kw):
    """real rectangles [tl,th]x[sl,sh]; polydisc radii 4/3 of the half widths"""
    t0=(tl+th)/2; s0=(sl+sh)/2; H1=(th-tl)/2*(4/3.)*(1+1e-9); H2=(sh-sl)/2*(4/3.)*(1+1e-9)
    o=model(t0,s0,H1,H2,rho,cf,m,NF=nf(t0,s0*.98),**kw); ra=o['ratio']; r=(ra.L()+ra.e)*F1+1e-12; lo,hi=ra.c.real-r,ra.c.real+r
    k,w,n,mu=o['k'],o['w'],o['nu'],o['mu']; den=(4*k+n).inv(); wm=mu*w.inv()*(1-2*(k*den)); wn=(k*k*(w.inv()*den)).up()
    dG=(poly([[2*i*q for q in x] for i,x in enumerate(cf) if i],mu,o['t'])*mu).up()       # |d nu_G/d mu|
    slope=wm.relo()*.999-wn*(dG+o['q']*rho/(H2/4*(m*tl/2)*.999)*1.001)         # d Re w*/d mu at fixed t, >0 wanted
    return o['q'],np.where(hi<1,-1,np.where(lo>1,1,0)),slope,o['parts'],dG*wn
def cover(tl,th,sl,sh,cf,rho,stat,depth=0,B=1500):
    for i in range(0,len(tl),B):
        a=[x[i:i+B] for x in (tl,th,sl,sh)]; q,z,sp,_,_=cells(*a,cf,rho); stat['n']+=len(q); fail=~(q<.98)
        zr=(~fail)&(z==0)&~(sp>0); I=np.where(zr)[0]
        for r2 in (.02,.01):                                    # threshold cells: smaller disc, same zero, for the slope
            if len(I)==0: break
            q2,z2,sp2,_,_=cells(*[x[I] for x in a],cf,r2); stat['n']+=len(I); I=I[~((q2<.98)&(sp2>0))]
        fail[I]=True; J=np.where((~fail)&(z==0)&(a[3]>=stat['shi']))[0]     # top row: smaller disc, same zero, to decide ratio > 1
        for r2 in (.02,.01):
            if len(J)==0: break
            q2,z2,_,_,_=cells(*[x[J] for x in a],cf,r2); stat['n']+=len(J); u=(q2<.98)&(z2==1); z[J[u]]=1; J=J[~u]
        fail[J]=True; good=~fail; stat['rows']+=int((good&(a[2]<=stat['slo'])&(z!=-1)).sum()+(good&(a[3]>=stat['shi'])&(z!=1)).sum()); stat['ok']+=int(good.sum()); stat['area']+=float(np.sum(((a[1]-a[0])*(a[3]-a[2]))[good])); stat['qmax']=max(stat['qmax'],float(q[good].max()) if good.any() else 0)
        for v in (-1,0,1): stat['z%d'%v]+=int((good&(z==v)).sum())
        stat['zmin']=min(stat['zmin'],float(a[2][good&(z==0)].min()) if (good&(z==0)).any() else 9); stat['zmax']=max(stat['zmax'],float(a[3][good&(z==0)].max()) if (good&(z==0)).any() else 0)
        if fail.any():
            if depth>=5: raise ArithmeticError('depth t=%s s=%s'%(a[0][fail][:3],a[2][fail][:3]))
            f=[x[fail] for x in a]; tm=(f[0]+f[1])/2; sm=(f[2]+f[3])/2
            cover(np.concatenate([f[0],tm,f[0],tm]),np.concatenate([tm,f[1],tm,f[1]]),np.concatenate([f[2],f[2],sm,sm]),np.concatenate([sm,sm,f[3],f[3]]),cf,rho,stat,depth+1)
def strip(i,cf,slo,shi,dl=.007):
    nt=int(np.ceil((EDG[i+1]-EDG[i])/dl)); te=tof(np.linspace(EDG[i],EDG[i+1],nt+1)); ns=int(np.ceil(np.log(shi/slo)/dl)); se=np.exp(np.linspace(np.log(slo),np.log(shi),ns+1)); se[0]=slo; se[-1]=shi
    a,b=np.meshgrid(np.arange(nt),np.arange(ns),indexing='ij'); a,b=a.ravel(),b.ravel(); st=dict(strip=i,t0=te[0],t1=te[-1],n=0,ok=0,area=0.,qmax=0.,zmin=9.,zmax=0.); st.update({'z-1':0,'z0':0,'z1':0,'rows':0,'slo':slo,'shi':shi})
    cover(te[a],te[a+1],se[b],se[b+1],cf,RHO,st); full=(te[-1]-te[0])*(shi-slo); assert abs(st['area']/full-1)<1e-9; return st
if __name__=='__main__':
    wd,secs=sys.argv[1],float(sys.argv[2]); T0=time.time(); f=os.path.join(wd,'region_o.state'); st=json.load(open(f)) if os.path.exists(f) else {}; cf=json.load(open(os.path.join(DATA,'nu_ref.json')))['cf']
    todo=lambda:[k for k in ['s%d'%i for i in range(39,-1,-1)] if k not in st]
    while todo() and time.time()-T0<secs:
        k=todo()[0]
        try: st[k]=strip(int(k[1:]),cf,SMIN,SMAX)
        except (ArithmeticError,AssertionError) as e: print('RESULT region O FAIL strip %s: %s'%(k,e)); sys.exit(1)
        json.dump(st,open(f,'w'))
    if todo(): print('PARTIAL %d strips done'%len(st)); sys.exit(0)
    S=[st['s%d'%i] for i in range(NS)]; aa=lambda x:2*x/(1+x*x)
    good=all(S[i]['t1']==S[i+1]['t0'] for i in range(NS-1)) and S[0]['t0']<=.1000001 and all(v['rows']==0 and SMIN<v['zmin'] and v['zmax']<SMAX for v in S)
    lo=min(v['zmin'] for v in S); hi=max(v['zmax'] for v in S)
    print('RESULT region O: %d boxes in %d strips certified, a in [%.6f,%.6f], mu/Om in [0.05,1.05], ratio below 1 in the bottom row and above 1 in the top row, |nu-nu_ref|<%.2f, largest Rouche quotient %.3f, threshold boxes mu/Om in [%.4f,%.4f] %s'%(sum(v['ok'] for v in S),NS,aa(S[0]['t0']),aa(S[-1]['t1']),RHO,max(v['qmax'] for v in S),lo,hi,'OK' if good else 'FAIL'))
