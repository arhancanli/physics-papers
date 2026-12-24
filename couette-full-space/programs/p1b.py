"""PROGRAM 1, second part: strain bound; residuals of the stored flow and of the stored modes; existence of the flow and count of the eigenvalues (Arb). arguments: strain|data|exist|count CFG"""
from p1 import *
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
    sm=max(float((sum(arb(float(c0))*arb((2*k+1)/65536.,1/65536.)**(2*i) for i,c0 in enumerate(cfg['s']))).upper()) for k in range(32768));ok&=sm<=cfg['smax']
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
def functional(C1,terms,Re,clA,clB,clt):
    """g = <C1,.> + Re*sum sign*conv ; terms (sign,kind,A,B,lamA,lamB). Returns iterator over keys (key, list m, g, |g|-version) for ALL test functions where g is not zero"""
    mj=max(dims(t[2])[2]+dims(t[3])[2] for t in terms);M=mj+8;Q=(mj+4+M+3)//2+2;Q+=Q%2;Q+=2*(Q<M+2);y,w,T=tables(M,Q);S=[]
    for (sg,kind,A,B,la,lb),kA,kB in zip(terms,clA,clB):
        r=[]
        for ab in (False,True):
            F,D=fourier(A,T,y if la else None,ab,kA);F2,D2=fourier(B,T,y if lb else None,ab,kB);LB,NB,_=dims(B);fa=(1j*al*np.arange(-LB,LB+1))[:,None,None,None];fb=(1j*ga*np.arange(-NB,NB+1))[None,:,None,None]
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
                m=alist(ty,l,n,M,p,clt)
                if not len(m): continue
                if ty==0:
                    h=np.conj(coef(0,l,n,p,1,1,clt));ex,ez=-1j*a/k2*h,-1j*b/k2*h;v1=(ex*f[0]+ez*f[2]).real;v0=(h*f[1]).real;g=Re*mu*(T[1][m]@(w*v1)+T[0][m]@(w*v0));ga_=Re*mu*(abs(T[1][m])@(w*(abs(ex)*fa[0]+abs(ez)*fa[2]))+abs(T[0][m])@(w*abs(h)*fa[1]))
                else:
                    h=np.conj(coef(1,l,n,p,1,1,clt)) if k2 else 1.;cx,cz=(-1j*b/k*h,1j*a/k*h) if k2 else ((1.,0.) if clt[0]>0 else (0.,1.));v=(cx*f[0]+cz*f[2]).real;g=Re*mu*(T[3][m]@(w*v));ga_=Re*mu*(abs(T[3][m])@(w*(abs(cx)*fa[0]+abs(cz)*fa[2])))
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
def norm(C,cl):
    s=0.
    for (ty,l,n,p),(m,x) in C.items(): a=alist(ty,l,n,int(m.max())+1,p,cl);z=np.zeros(len(a));z[(m-a[0])//2]=x;s+=z@bandgram(ty,a,l,n)@z
    return math.sqrt(s)
def supgrid(C,cl,fac=16):
    """sup |f| of a stored field: e.f (e = direction at the maximum) is a trigonometric polynomial of degree L, N, d in x, z, arccos y; one move at distance s loses at most (1-cos(deg s)) sup"""
    L,N,J=dims(C);d=J+2;Mx,Mz,My=fac*max(L,1),fac*max(N,1),2*(fac*d//2);ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];T=pts(J,ys);F,_=fourier(C,T,None,False,cl);Fa,_=fourier(C,T,None,True,cl);ex=np.exp(2j*np.pi*np.outer(np.arange(Mx),np.arange(-L,L+1))/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),np.arange(-N,N+1))/Mz);b=0.
    for q in range(len(ys)): b=max(b,float(sum((ex@F[:,:,i,q]@ez.T).real**2 for i in range(3)).max()))
    ea=gam(DEPTH)*4*Fa.sum((0,1)).max()+1e-12;return (math.sqrt(b)+2*ea)/(1-(1-math.cos(math.pi*L/Mx))-(1-math.cos(math.pi*N/Mz))-(1-math.cos(math.pi*d/(2*My))))*UP
def solution(cfg):
    """residual of the stored flow, sup of the part cut off, norms"""
    Re,C=loadsol(cfg['sol']);_,hi=trunc(C,*cfg['cut']);d=DN(0)
    for kk,m,g,ga_ in functional(C,[(1.,0,C,C,True,True)],Re,[S0],[S0],S0): d.add(kk,m,g,ga_)
    o=dict(res=d.val(),w=supfield(hi),nu=norm(C,S0),nx=norm({k:v for k,v in C.items() if k[1]>0},S0),nz=norm({k:v for k,v in C.items() if k[2]>0},S0));json.dump(o,open(cfg['out']+'_sol1.json','w'))
    pr('RESULT solution OK: dual norm of the residual <= %.4e (rounding %.1e), sup|u_h-u_l| <= %.3e, |u_h| %.9f, x-dependent part %.6f, z-dependent part %.6f, unknowns %d  %.0fs mem %.0f'%(o['res'],math.sqrt(d.e),o['w'],o['nu'],o['nx'],o['nz'],sum(len(v[0]) for v in C.values()),time.time()-T0,mem()))
def data(cfg):
    Re,C=loadsol(cfg['sol']);cl=NAMES[cfg['cls']];mo=modes(cfg,cl);k_=len(mo);mu=cfg['mu'];o=dict(k=k_,G=[[0.]*k_ for _ in mo],Ge=[[0.]*k_ for _ in mo],P=[[0.]*k_ for _ in mo],f=[[0.]*k_ for _ in mo],R=[0.]*k_,Ra=[0.]*k_,n=[],s=[])
    for j,(phi,psi) in enumerate(mo):
        for V,W,sgn,terms,kA,kB,nm in ((phi,1,1.,[(1.,0,C,phi,True,False),(1.,0,phi,C,False,True)],[S0,cl],[cl,S0],'R'),(psi,0,-1.,[(-1.,0,C,psi,True,False),(1.,1,psi,C,False,True)],[S0,cl],[cl,S0],'Ra')):
            d=DN(0);F=L2Dual(V,cl);P=[0.]*k_;Pe=[0.]*k_;G=[0.]*k_;Ge=[0.]*k_
            for kk,m,g,ga_ in functional(V,terms,Re,kA,kB,cl):
                h=F.on(kk,m,np.eye(len(m)));ha=F.on(kk,m,np.eye(len(m)),True)
                for i in range(k_):
                    W_=mo[i][W]
                    if kk in W_: x=np.zeros(len(m));x[(W_[kk][0]-m[0])//2]=W_[kk][1];P[i]+=x@(g-mu[j]*h);Pe[i]+=gam(DEPTH)*UP*(abs(x)@(ga_+abs(mu[j])*ha));G[i]+=x@h;Ge[i]+=gam(DEPTH)*UP*(abs(x)@ha)
                d.add(kk,m,g-mu[j]*h,ga_+abs(mu[j])*ha)
            o[nm][j]=d.val();o['n'].append(norm(V,cl)*UP);o['s'].append(supgrid(V,cl))
            if nm=='R':
                for i in range(k_): o['P'][j][i]=abs(P[i])+Pe[i];o['G'][j][i]=G[i];o['Ge'][j][i]=Ge[i]
            pr('  mode %d %s: residual (dual norm) <= %.3e, paired with the other side %s, norm %.6f, sup <= %.4f  %.0fs mem %.0f'%(j,nm,d.val(),' '.join('%.1e'%(abs(a)+b) for a,b in zip(P,Pe)),o['n'][-1],o['s'][-1],time.time()-T0,mem()))
    for j in range(k_):
        for i in range(k_):
            d=DN(0)
            for kk,m,g,ga_ in functional({},[(1.,1,mo[i][1],mo[j][0],False,False),(-1.,0,mo[j][0],mo[i][1],False,False)],Re,[cl,cl],[cl,cl],S0): d.add(kk,m,g,ga_)
            o['f'][j][i]=d.val()
    json.dump(o,open(cfg['out']+'_data1.json','w'));pr('RESULT data OK: class %s, %d pairs, (phi_j,psi_i) %s, |f_ji| <= %s  %.0fs mem %.0f'%(cfg['cls'],k_,o['G'],o['f'],time.time()-T0,mem()))
X=lambda v:arb(float(v));up=lambda v:X(v)*(1+arb(0,1e-12));S_=lambda v:v.str(7,radius=False)
def beta_():
    """|b(v,w,e)| <= beta |v||w||e| (averages over the box): Hoelder with exponents 3, 2, 6 is not used; as in the existence claim of the earlier box: extension by linear cut-off of lengths h1, h2 and the sharp Sobolev constant"""
    pi=arb.pi();Lx,Lz=2*pi/X(al),2*pi/X(ga);S3=4/(3*(2*pi**2)**(arb(2)/3));best=None
    for h1 in range(4,120):
        for h2 in range(4,120):
            x,z=h1/20.,h2/20.;A=float(Lx.mid())+2*x/3;B=float(Lz.mid())+2*z/3;t=A*B+(2/x*B+2/z*A)*4/np.pi**2
            if best is None or t<best[0]: best=(t,h1,h2)
    h1,h2=arb(best[1])/20,arb(best[2])/20;A,B=Lx+2*h1/3,Lz+2*h2/3;f6=S3*(A*B+(2/h1*B+2/h2*A)*4/pi**2)/(Lx*Lz)**(arb(1)/3);return (2/pi).sqrt()*(f6**(arb(3)/4))
def tval(cfg,o,r,Re): p1=4/arb.pi()*Re*up(o['w']);p=p1+2*Re*beta_()*r;return 2*(X(cfg['kappa'])*X(cfg['eta'])).sqrt()-p,p1,p
def exist(cfg):
    """class SSS, one pair: bound M of the inverse of the linearisation at u_h, then Newton-Kantorovich"""
    assert cfg['cls']=='SSS';Re=X(loadsol(cfg['sol'])[0]);o=json.load(open(cfg['out']+'_sol1.json'));d=json.load(open(cfg['out']+'_data1.json'));t,p1,_=tval(cfg,o,arb(0),Re);m,th=X(cfg['mu'][0]),X(cfg['theta'][0]);G=X(d['G'][0][0])+arb(0,d['Ge'][0][0]);N0=m+th*G
    ok=bool(t>0) and bool(N0>0) and bool(m<0);R,Ra,nf,ng=up(d['R'][0]),up(d['Ra'][0]),up(d['n'][0]),up(d['n'][1]);B=th/N0*(nf+R/t)/abs(m);q1=B*Ra;ok=ok and bool(q1<1);M=(1/t+B*ng)/(1-q1);be=beta_();q=4*M*M*Re*be*up(o['res']);ok=ok and bool(q<1)
    if ok: r=2*M*up(o['res'])/(1+(1-q).sqrt());ok=bool(up(o['nx'])*(1-arb(0,1e-9))>r) and bool(up(o['nz'])*(1-arb(0,1e-9))>r);rr=float(r.upper())*UP;json.dump(dict(r=rr),open(cfg['out']+'_r1.json','w'));nu=up(o['nu']);pr('  t (at u_h) %s, M %s, beta %s, q %s, uniqueness radius %s, wall shear %s +- %s'%(S_(t),S_(M),S_(be),S_(q),S_(1/(2*M*Re*be)),S_(1+nu**2/2),S_(nu*r+r*r/2)))
    pr('RESULT exist %s'%('OK: a steady solution u* with |u*-u_h| <= %.5e, depending on x and on z'%rr if ok else 'FAIL'));return ok
def count(cfg):
    Re=X(loadsol(cfg['sol'])[0]);o=json.load(open(cfg['out']+'_sol1.json'));r=X(cfg['r']);assert cfg['r']>=json.load(open(cfg['out']+'_r1.json'))['r'];t,p1,p=tval(cfg,o,r,Re);de=X(cfg['delta']);mu=cfg['mu'];k=len(mu);ok=bool(t>0);pr('  p = %s (cut) + flow = %s, t = %s'%(S_(p1),S_(p),S_(t)))
    if k==0: pr('RESULT count %s: class %s, no eigenvalue with Re z <= %s, all growth rates < %s'%('OK' if ok else 'FAIL',cfg['cls'],S_(de),S_(-de/Re)));return ok
    d=json.load(open(cfg['out']+'_data1.json'));assert d['k']==k;th=[X(v) for v in cfg['theta']];c=4/arb.pi()*Re*r;R=[up(d['R'][i])+c*up(d['s'][2*i]) for i in range(k)];Ra=[up(d['Ra'][i])+c*up(d['s'][2*i+1]) for i in range(k)]
    nu=[X(d['G'][i][i])-X(d['Ge'][i][i])+(X(mu[i])-de)/th[i] for i in range(k)];off=sum(((abs(X(d['G'][j][i]))+X(d['Ge'][j][i]))**2 for j in range(k) for i in range(k) if i!=j),arb(0)).sqrt();low=min(float(v.lower()) for v in nu)*(1-1e-12);den=X(low)-off;ok=ok and bool(den>0) and all(v>0 for v in cfg['theta'])
    P=sum(((up(d['P'][j][i])+r*up(d['f'][j][i])+R[j]*Ra[i]/t)**2 for j in range(k) for i in range(k)),arb(0)).sqrt();E=P/den;ok=ok and all(bool(E<abs(X(m)-de)) for m in mu);inside=sum(m<cfg['delta'] for m in mu)
    pr('  residuals with the true flow %s %s, smallest nu %.4e, off-diagonal %s'%([S_(v) for v in R],[S_(v) for v in Ra],low,S_(off)));pr('RESULT count %s: class %s, exactly %d eigenvalue(s) with Re z <= %s, each within %s of one of %s (growth rate within %s of %s); all others have growth rate < %s'%('OK' if ok else 'FAIL',cfg['cls'],inside,S_(de),S_(E),mu,S_(E/Re),[round(-m/float(Re.mid()),8) for m in mu],S_(-de/Re)));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'solution':solution,'data':data,'exist':exist,'count':count,'strain':verify_strain}[sys.argv[1]](cfg)
