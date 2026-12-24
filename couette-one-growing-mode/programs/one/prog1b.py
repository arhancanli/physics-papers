"""PROGRAM 1, second part: strain bound, residuals of the stored coefficients, near-null vectors, final inequality."""
from prog1 import *
def pts(J,ys):    # the same tables at given Arb points (no weights); an entry that is not a clean relative value gets an absolute error 1e-30 (added to the error)
    T=np.zeros((5,J,len(ys)));sq=[(arb(2*j+1)/2).sqrt() for j in range(J+3)];f=lambda x:float(x.mid())
    for q,yy in enumerate(ys):
        P=[arb(1),yy]
        for j in range(1,J+4): P.append(((2*j+1)*yy*P[j]-j*P[j-1])/(j+1))
        for m in range(J):
            j=m+1;T[4,m,q]=f(sq[j]*P[j]);T[3,m,q]=f(sq[j]*(P[j+1]-P[j-1])/(2*j+1));j=m+2;T[2,m,q]=f(sq[j]*P[j]);T[1,m,q]=f(sq[j]*(P[j+1]-P[j-1])/(2*j+1));T[0,m,q]=f(sq[j]/(2*j+1)*((P[j+2]-P[j])/(2*j+3)-(P[j]-P[j-2])/(2*j-1)))
    return T
def supfield(C):
    """sup over the box of |field| (no laminar part): sum over the Fourier modes of the sup in y, polynomials of degree d sampled at cos(pi k/M), M=8d"""
    if not C: return 0.
    J=max(int(v[0].max()) for v in C.values())+1;d=J+3;M=8*d;ys=[(arb.pi()*k/M).cos() for k in range(M+1)];T=pts(J,ys);c=math.cos(math.pi/16)*(1-1e-12);s=0.
    for (ty,l,n,p),(m,x) in C.items():
        g=lambda i:(abs(x@T[i][m]).max()+gam(DEPTH)*(abs(x)@abs(T[i][m])).max()+1e-25)/c
        s+=(math.sqrt(g(1)**2/ksq(l,n)+g(0)**2) if ty==0 else g(3))*UP
    return s
def verify_strain(cfg,fac=30):
    """s(y)+D(U+u_l) >= 0 for all x,y,z and s<=smax. For a trigonometric polynomial h of degree N with |h|<=k at its extremum, h at distance d is >= k cos(N d) (Bernstein-Szego)"""
    Re,C=loadsol(cfg['sol']);lo,_=trunc(C,*cfg['cut']);L,N,J=dims(lo);d=max(J+2,2*len(cfg['s'])-2);Mx,Mz,My=2*((fac*L+1)//2),fac*N,2*((fac*d//2+1)//2);cx=math.cos(math.pi*L/Mx);cz=math.cos(math.pi*N/Mz);cy=math.cos(math.pi*d/(2*My));c=cx*cz*cy*(1-1e-12)
    ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];T=pts(J,ys);y=np.array([float(t.mid()) for t in ys]);F,D=fourier(lo,T,y,False);Fa,Da=fourier(lo,T,y,True);l=np.arange(-L,L+1);n=np.arange(-N,N+1)
    ex=np.exp(2j*np.pi*np.outer(np.arange(Mx//2),l)/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),n)/Mz);sv=np.array([float(sum(arb(float(c0))*t**(2*i) for i,c0 in enumerate(cfg['s'])).mid()) for t in ys])
    G=[F*(1j*al*l)[:,None,None,None],D,F*(1j*ga*n)[None,:,None,None]];ea=gam(DEPTH)*max((Fa*(al*abs(l))[:,None,None,None]).sum((0,1)).max(),Da.sum((0,1)).max(),(Fa*(ga*abs(n))[None,:,None,None]).sum((0,1)).max())*4+1e-12;lo_=9.;hi=0.;Sg=float(cfg.get('Sg',3.3))
    eta=Sg/c/2*((1-cx)+(1-cz)+(1-cy))*(1+1e-3)+1e-8;      # one-sided form: the three moves lose at most (sup|h| /2 after centring)(1-cos) each
    ok=ea<1e-9;bad=0
    for q in range(len(ys)):
        g=[[(ex@G[i][:,:,k,q]@ez.T).real for k in range(3)] for i in range(3)];A=[[.5*(g[i][k]+g[k][i]) for k in range(3)] for i in range(3)]
        for sg,sh in ((1.,sv[q]-eta),(-1.,Sg-1e-8-sv[q])):       # G-eta>0 ; Sg-G>0  with G=s+D
            a,b,e=[sg*A[i][i]+sh for i in range(3)];p,r,t=sg*A[0][1],sg*A[0][2],sg*A[1][2];m2=a*b-p*p;m3=a*(b*e-t*t)-p*(p*e-t*r)+r*(p*t-b*r);w=min(a.min(),m2.min(),m3.min());ok&=bool(w>1e-10);bad+=int(not w>1e-10)
    sm=max(float((sum(arb(float(c0))*arb((2*k+1)/4000.,1/4000.)**(2*i) for i,c0 in enumerate(cfg['s']))).upper()) for k in range(2000));ok&=sm<=cfg['smax']
    pr('RESULT strain %s: grid %dx%dx%d, eta %.4f, float error %.1e, bad slabs %d, sup s <= %.4f, %.0fs mem %.0f'%('OK' if ok else 'FAIL',Mx//2,Mz,len(ys),eta,ea,bad,sm,time.time()-T0,mem()));return ok
def conv(A,LA,NA,B,LB,NB,l,n,kind,fa,fb):
    """kind 0: sum A_j(l-a,n-b) d_j B_i(a,b); kind 1: sum A_i(l-a,n-b) d_k B_i(a,b). B=(F*fa, D, F*fb) stacked as [dir]"""
    a0,a1=max(-LB,l-LA),min(LB,l+LA);b0,b1=max(-NB,n-NA),min(NB,n+NA)
    if a0>a1 or b0>b1: return None
    X=A[LA+l-a1:LA+l-a0+1,NA+n-b1:NA+n-b0+1][::-1,::-1];sl_=(slice(LB+a0,LB+a1+1),slice(NB+b0,NB+b1+1));r=np.zeros((3,X.shape[-1]),X.dtype)
    for j in range(3):
        if kind==0:
            for i in range(3): r[i]+=(X[:,:,j]*B[j][sl_][:,:,i]).sum((0,1))
        else:
            for i in range(3): r[j]+=(X[:,:,i]*B[j][sl_][:,:,i]).sum((0,1))
    return r
def functional(C1,terms,Re,Jmax,sub=None,want=()):
    """g = <C1,.> + Re*sum sign*conv ; terms (sign,kind,A,B,lamA,lamB). Returns iterator over keys (key, list m, g, |g|-version) for ALL test functions where g is not zero"""
    mj=max(dims(t[2])[2]+dims(t[3])[2] for t in terms);M=mj+8;Q=(mj+4+M+3)//2+2;Q+=Q%2;y,w,T=tables(M,Q);S=[]
    for sg,kind,A,B,la,lb in terms:
        r=[]
        for ab in (False,True):
            F,D=fourier(A,T,y if la else None,ab);F2,D2=fourier(B,T,y if lb else None,ab);LB,NB,_=dims(B);fa=(1j*al*np.arange(-LB,LB+1))[:,None,None,None];fb=(1j*ga*np.arange(-NB,NB+1))[None,:,None,None]
            if ab: fa,fb=abs(fa),abs(fb)
            r.append((F,(F2*fa,D2,F2*fb)))
        S.append((sg,kind,dims(A)[:2],dims(B)[:2],r))
    Lm=max(s[2][0]+s[3][0] for s in S);Nm=max(s[2][1]+s[3][1] for s in S)
    for l in range(Lm+1):
        for n in range(Nm+1):
            f=np.zeros((3,Q),complex);fa=np.zeros((3,Q))
            for sg,kind,(LA,NA),(LB,NB),r in S:
                z=conv(r[0][0],LA,NA,r[0][1],LB,NB,l,n,kind,0,0)
                if z is not None: f+=sg*z;fa+=conv(r[1][0],LA,NA,r[1][1],LB,NB,l,n,kind,0,0)
            k2=ksq(l,n);k=math.sqrt(k2) if k2 else 1.;a,b=al*l,ga*n;mu=mult(l,n)
            for ty,p in KEYS:
                m=alist(ty,l,n,M,p)
                if not len(m): continue
                if ty==0:
                    h=np.conj(coef(0,l,n,p,1,1));ex,ez=-1j*a/k2*h,-1j*b/k2*h;v1=(ex*f[0]+ez*f[2]).real;v0=(h*f[1]).real;g=Re*mu*(T[1][m]@(w*v1)+T[0][m]@(w*v0));ga_=Re*mu*(abs(T[1][m])@(w*(abs(ex)*fa[0]+abs(ez)*fa[2]))+abs(T[0][m])@(w*abs(h)*fa[1]))
                else:
                    h=np.conj(coef(1,l,n,p,1,1)) if k2 else 1.;cx,cz=(-1j*b/k*h,1j*a/k*h) if k2 else (1.,0.);v=(cx*f[0]+cz*f[2]).real;g=Re*mu*(T[3][m]@(w*v));ga_=Re*mu*(abs(T[3][m])@(w*(abs(cx)*fa[0]+abs(cz)*fa[2])))
                kk=(ty,l,n,p)
                if kk in C1: z=np.zeros(len(m));z[(C1[kk][0]-m[0])//2]=C1[kk][1];G=bandgram(ty,m,l,n);g=g+G@z;ga_=ga_+abs(G)@abs(z)
                yield kk,m,g,ga_
class DN:   # accumulates the dual norm
    def __init__(S,J): S.f=TailForm(0.,0.,None,None,J);S.a=S.e=0.;S.emax=0.;S.U={}
    def add(S,kk,m,g,ga_):
        ty,l,n,p=kk
        if kk not in S.U or len(S.U[kk][0])!=len(m): S.U[kk]=S.f(ty,m,l,n)
        U,e=S.U.pop(kk);S.emax=max(S.emax,e);S.a+=((U@g)**2).sum();S.e+=((gam(DEPTH)*UP*(abs(U)@ga_))**2).sum()
    def val(S): return (math.sqrt(S.a)*UP+math.sqrt(S.e))/math.sqrt(1-S.emax)*UP
def norm(C,add=0.):
    s=0.
    for (ty,l,n,p),(m,x) in C.items(): a=alist(ty,l,n,int(m.max())+1,p);z=np.zeros(len(a));z[(m-a[0])//2]=x;s+=z@bandgram(ty,a,l,n)@z
    return math.sqrt(s)
def verify_data(cfg):
    Re,C=loadsol(cfg['sol']);lo,hi=trunc(C,*cfg['cut']);O=Op(lo,Re,cfg['Lam']);Z=np.load(cfg['low']);vec=lambda row:split({tuple(map(int,k.split('_'))):(Z[k][0].astype(int),Z[k][row]) for k in Z.files if k!='mu'});q,psi=vec(1),vec(2);A=Dual(Z,3);B=Dual(Z,4);out={}
    d=DN(0);PF=0.;PFe=0.;sF=0.;sFe=0.;J=0
    for kk,m,g,ga_ in functional(C,[(1.,0,C,C,True,True)],Re,0):
        d.add(kk,m,g,ga_)
        if kk in O.U: a,U=O.U[kk];i=len(a);assert i<=len(m) and (a==m[:i]).all();PF+=((U@g[:i])**2).sum();PFe+=((gam(DEPTH)*UP*(abs(U)@ga_[:i]))**2).sum()
        if kk in psi: x=np.zeros(len(m));x[(psi[kk][0]-m[0])//2]=psi[kk][1];sF+=x@g;sFe+=gam(DEPTH)*UP*(abs(x)@ga_)
    out.update(delta=d.val(),PF=(math.sqrt(PF)+math.sqrt(PFe))*UP,psiF=(abs(sF)+sFe)*UP);pr('  residual: delta <= %.3e (rounding part %.1e), on the block <= %.2e, |<psi,F>| <= %.2e  %.0fs mem %.0f'%(out['delta'],math.sqrt(d.e),out['PF'],out['psiF'],time.time()-T0,mem()))
    for nm,C1,terms,V,W in (('a',q,[(1.,0,C,q,True,False),(1.,0,q,C,False,True)],A,psi),('b',psi,[(-1.,0,C,psi,True,False),(1.,1,psi,C,False,True)],B,q)):
        d=DN(0);mu=0.;me=0.;nh=DN(0)
        for kk,m,g,ga_ in functional(C1,terms,Re,0):
            if kk in W: x=np.zeros(len(m));x[(W[kk][0]-m[0])//2]=W[kk][1];mu+=x@g;me+=gam(DEPTH)*UP*(abs(x)@ga_)
            z=V.d.get(kk[:3]);h=np.zeros(len(m))
            if z is not None: s=z[0]%2==kk[3];h[(z[0][s]-m[0])//2]=z[1][s]
            nh.add(kk,m,h,abs(h));d.add(kk,m,g-h,ga_+abs(h))
        out.update({'r_'+nm:d.val(),'n_'+nm:nh.val(),'mu_'+nm:(mu-me*UP,mu+me*UP)});pr('  %s: |%s^| <= %.6f, |%s-%s^| <= %.2e, mu in %.9f +- %.1e  %.0fs mem %.0f'%(nm,nm,out['n_'+nm],nm,nm,out['r_'+nm],mu,me,time.time()-T0,mem()))
    out.update(nq=norm(q)*UP,npsi=norm(psi)*UP,w=supfield(hi),nu=norm(C),nu3=norm({k:v for k,v in C.items() if k[1]>0}),n=sum(len(v[0]) for v in C.values()));json.dump(out,open(cfg['Y'].replace('_Y.npy','_data.json'),'w'));pr('RESULT data OK: |q| %.6f |psi| %.6f sup|u_h-u_l| <= %.3e |u_h| %.9f x-dependent part %.6f unknowns %d  %.0fs mem %.0f'%(out['nq'],out['npsi'],out['w'],out['nu'],out['nu3'],out['n'],time.time()-T0,mem()))
def final(cfg):
    Re=loadsol(cfg['sol'])[0];o=json.load(open(cfg['Y'].replace('_Y.npy','_data.json')));pi=arb.pi();a_=arb(fmpq(57,50));g_=arb(fmpq(5,2));Lx,Lz=2*pi/a_,2*pi/g_;S3=4/(3*(2*pi**2)**(arb(2)/3));best=None
    for h1 in range(4,120):
        for h2 in range(4,120):
            x,z=h1/20.*1.,h2/20.;X=float(Lx.mid())+2*x/3;Zz=float(Lz.mid())+2*z/3;t=X*Zz+(2/x*Zz+2/z*X)*4/np.pi**2
            if best is None or t<best[0]: best=(t,h1,h2)
    h1,h2=arb(best[1])/20,arb(best[2])/20;X,Zz=Lx+2*h1/3,Lz+2*h2/3;f6=S3*(X*Zz+(2/h1*Zz+2/h2*X)*4/pi**2)/(Lx*Lz)**(arb(1)/3);beta=(2/pi).sqrt()*(f6**(arb(3)/4))
    A=lambda v:arb(float(v))*(1+arb(0,1e-12));Re=arb(Re);kap,c,th=A(cfg['kappa']),A(cfg['c'])*(1+A(1e-6)),A(cfg['theta']);p=4/pi*Re*A(o['w']);pp=p+abs(th)*(A(o['r_a'])*(A(o['n_b'])+A(o['r_b']))+A(o['n_a'])*A(o['r_b']));k1=kap-pp-2*c*pp**2
    tc=(-1+(1+4*c*kap).sqrt())/(2*c);t=tc-pp;mu=arb(0.5*(o['mu_a'][0]+o['mu_a'][1]),0.5*(o['mu_a'][1]-o['mu_a'][0])*1.001+1e-15);Xf=abs(th/(1+th*mu));Y=A(o['delta'])/k1+(2*c/k1).sqrt()*A(o['PF'])+Xf*A(o['nq'])*A(o['psiF'])
    C2=Re*beta*(1/t+Xf*A(o['nq'])*A(o['npsi']));q=4*Y*C2;ok=(k1>0) and (t>0) and (1+th*mu>0) and (q<1);s=lambda v:v.str(8,radius=False)
    pr('  beta %s, p %s, p\' %s, kappa\' %s, t\' %s, factor %s, mu %s'%tuple(map(s,(beta,p,pp,k1,t,Xf,mu))));pr('  Y %s, C2 %s, 4 Y C2 = %s'%(s(Y),s(C2),s(q)))
    if ok:
        r=2*Y/(1+(1-q).sqrt());R=1/(2*C2);nu=A(o['nu']);ok=(nu>r) and (A(o['nu3'])>r);D=1+nu**2/2;pr('  radius of existence %s, radius of uniqueness %s, |u_h| %s, wall shear 1+|u|^2/2 in %s +- %s'%(s(r),s(R),s(nu),s(D),s(nu*r+r*r/2)))
    pr('RESULT final %s'%('OK: a steady solution exists within the radius of existence, not laminar, depending on x' if ok else 'FAIL'));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'strain':verify_strain,'data':verify_data,'final':final}[sys.argv[1]](cfg)
