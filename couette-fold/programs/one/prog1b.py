"""PROGRAM 1 (fold), second part: strain bound, residuals and norms of the stored fields, fold theorem in ball arithmetic."""
import prog1
from prog1 import *
prog1.DEPTH=DEPTH=20000      # longer sums than in the operator step (all Fourier shifts of the product); asserted in functional()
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
def verify_strain(cfg,fac=52):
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
def functional(C1,terms,Re,Jmax,sub=None,want=()):
    """g = <C1,.> + Re*sum sign*conv ; terms (sign,kind,A,B,lamA,lamB). Returns iterator over keys (key, list m, g, |g|-version) for ALL test functions where g is not zero"""
    mj=max(dims(t[2])[2]+dims(t[3])[2] for t in terms);M=mj+8;Q=(mj+4+M+3)//2+2;Q+=Q%2;assert DEPTH>sum(3*(2*min(dims(t[2])[0],dims(t[3])[0])+1)*(2*min(dims(t[2])[1],dims(t[3])[1])+1) for t in terms[:1])+4*Q+4*M+300*len(terms)
    y,w,T=tables(M,Q);S=[]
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
def ip(C1,C2):   # <x,y> in V with an error bound
    s=e=0.
    for k in C1.keys()&C2.keys():
        ty,l,n,p=k;(m,x),(m2,y)=C1[k],C2[k];a=alist(ty,l,n,int(max(m.max(),m2.max()))+1,p);X=np.zeros(len(a));Y=np.zeros(len(a));X[(m-a[0])//2]=x;Y[(m2-a[0])//2]=y;G=bandgram(ty,a,l,n);s+=X@G@Y;e+=abs(X)@abs(G)@abs(Y)
    return s,gam(DEPTH)*UP*e+1e-300
def pair(X,kk,m,g,ga_):   # value of the functional g at the field X on the key kk
    if kk not in X: return 0.,0.
    x=np.zeros(len(m));x[(X[kk][0]-m[0])//2]=X[kk][1];return x@g,gam(DEPTH)*UP*(abs(x)@ga_)
def supgrid(C,fac=24):
    """sup |field| (no laminar part): for a unit vector e, e.field is a trigonometric polynomial in x, z, arccos y of degrees L, N, d; from its maximum M the value at angular
    distance a=sum(degree*distance) is >= M cos a (Bernstein-Szego), so M <= (maximum over the grid)/cos a. y>=0 is enough (inversion)."""
    L,N,J=dims(C);d=J+2;Mx,Mz=fac*max(L,1),fac*max(N,1);My=2*((fac*d//2+1)//2);a=math.pi*L/Mx+math.pi*N/Mz+math.pi*d/(2*My);ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];T=pts(J,ys);F,_=fourier(C,T,None,False);Fa,_=fourier(C,T,None,True)
    er=gam(DEPTH)*4*Fa.sum((0,1)).max()*2+1e-20;l=np.arange(-L,L+1);n=np.arange(-N,N+1);ex=np.exp(2j*np.pi*(np.outer(np.arange(Mx),l)%Mx)/Mx);ez=np.exp(2j*np.pi*(np.outer(np.arange(Mz),n)%Mz)/Mz);m=0.
    for q in range(len(ys)): m=max(m,sum(((ex@F[:,:,k,q])@ez.T).real**2 for k in range(3)).max())
    return (math.sqrt(m)*UP+2*er)/(math.cos(a)*(1-1e-12))
def verify_data(cfg):
    R0,C=loadsol(cfg['sol']);q=loadsol(cfg['sol'],'q')[1];psi=loadsol(cfg['sol'],'psi')[1];lo,hi=trunc(C,*cfg['cut']);ql,qh=trunc(q,*cfg['cut']);O=Op(lo,R0,cfg['Lam']);out={};U=O.U;del O
    def run(nm,C1,terms,pairs=(),block=False):
        d=DN(0);v={k:[0.,0.] for k,_ in pairs};PF=PFe=0.
        for kk,m,g,ga_ in functional(C1,terms,R0,0):
            d.add(kk,m,g,ga_)
            for k,Xf in pairs: a,b=pair(Xf,kk,m,g,ga_);v[k][0]+=a;v[k][1]+=b
            if block and kk in U: a,Ui=U[kk];i=len(a);assert i<=len(m) and (a==m[:i]).all();PF+=((Ui@g[:i])**2).sum();PFe+=((gam(DEPTH)*UP*(abs(Ui)@ga_[:i]))**2).sum()
        out[nm]=d.val();out.update({k:(v[k][0]-v[k][1]*UP,v[k][0]+v[k][1]*UP) for k in v})
        if block: out['PF']=(math.sqrt(PF)+math.sqrt(PFe))*UP
        pr('  |%s| <= %.4e (rounding %.1e) %s %s %.0fs mem %.0f'%(nm,out[nm],math.sqrt(d.e),' '.join('%s=%.8g+-%.1e'%(k,v[k][0],v[k][1]) for k in v),'on the block <= %.2e'%out['PF'] if block else '',time.time()-T0,mem()))
    run('F0',C,[(1.,0,C,C,True,True)],(('psiF',psi),),True)                             # F(u0,R0)
    run('Lq',q,[(1.,0,C,q,True,False),(1.,0,q,C,False,True)],(('psiLq',psi),))         # L q
    run('Lpsi',psi,[(-1.,0,C,psi,True,False),(1.,1,psi,C,False,True)],(('psiLq2',q),))  # L* psi
    run('bqq',{},[(1.,0,q,q,False,False)],(('gamma',psi),))                             # R0 b(q,q,.)
    run('mpsi',{},[(-1.,0,q,psi,False,False),(1.,1,psi,q,False,False)],(('gam2',q),))   # R0 (b(q,.,psi)+b(.,q,psi))
    for nm,a,b in (('uu',C,C),('qq',q,q),('pp',psi,psi),('psiu',psi,C),('psiq',psi,q),('dU',hi,hi),('dQ',qh,qh),('ul',lo,lo)): v,e=ip(a,b);out[nm]=(v-e,v+e)
    x3={k:v for k,v in C.items() if k[1]>0};v,e=ip(x3,x3);out['u3']=(v-e,v+e);out.update(w=supfield(hi),supq=min(supfield(q),supgrid(q)),n=sum(len(v[0]) for v in C.values()))
    json.dump(out,open(cfg['Y'].replace('_Y.npy','_data.json'),'w'));pr('RESULT data OK: |u0| %.9f |q| %.9f |psi| %.9f <psi,u0> %.6f <psi,q> %.6f |u0-u_l| %.2e |q-q_l| %.2e sup|u0-u_l| <= %.2e sup|q| <= %.4f, unknowns %d %.0fs mem %.0f'%(out['uu'][1]**.5,out['qq'][1]**.5,out['pp'][1]**.5,out['psiu'][0],out['psiq'][0],out['dU'][1]**.5,out['dQ'][1]**.5,out['w'],out['supq'],out['n'],time.time()-T0,mem()))
def betaconst():
    pi=arb.pi();a_=arb(fmpq(57,50));g_=arb(fmpq(5,2));Lx,Lz=2*pi/a_,2*pi/g_;S3=4/(3*(2*pi**2)**(arb(2)/3));best=None
    for h1 in range(4,120):
        for h2 in range(4,120):
            x,z=h1/20.*1.,h2/20.;X=float(Lx.mid())+2*x/3;Zz=float(Lz.mid())+2*z/3;t=X*Zz+(2/x*Zz+2/z*X)*4/np.pi**2
            if best is None or t<best[0]: best=(t,h1,h2)
    h1,h2=arb(best[1])/20,arb(best[2])/20;X,Zz=Lx+2*h1/3,Lz+2*h2/3;f6=S3*(X*Zz+(2/h1*Zz+2/h2*X)*4/pi**2)/(Lx*Lz)**(arb(1)/3);return (2/pi).sqrt()*(f6**(arb(3)/4))
def final(cfg,tell=True):
    """fold theorem in ball arithmetic; every letter is an upper bound (kappa', t', eta: lower bounds). s0, rho, rho0 are chosen, then checked"""
    R0=loadsol(cfg['sol'])[0];o=json.load(open(cfg['Y'].replace('_Y.npy','_data.json')));pi=arb.pi();be=betaconst();A=lambda v:arb(float(v))*(1+arb(0,1e-12));H=lambda x:arb(x.upper());Lo=lambda x:arb(x.lower());R=arb(R0);k,c,th=A(cfg['kappa']),A(cfg['c'])*(1+A(1e-6)),arb(cfg['theta']);nm=lambda t:H(A(o[t][1]).sqrt())
    iv=lambda t:A(o[t][0]).union(A(o[t][1]));mx=lambda t:H(A(max(abs(o[t][0]),abs(o[t][1]))));nq,nps,nu=nm('qq'),nm('pp'),nm('uu');ra,rb,bq,mps=[A(o[t]) for t in ('Lq','Lpsi','bqq','mpsi')];Bq=H(4/pi*R*A(o['supq']));psq=mx('psiq');assert 1.9>float(nq) and float(iv('qq').lower())>.99
    p=H(4/pi*R*A(o['w'])+th*(nm('dU')*nq+nm('ul')*nm('dQ'))+ra*nq);k1=Lo(k-p-2*c*p*p);tc=(-1+(1+4*c*k).sqrt())/(2*c);t=Lo(tc-p)
    if k1>0: t2=Lo((-1+(1+8*c*k1).sqrt())/(4*c));t=t2 if float(t2)>float(t) else t
    psia=mx('psiLq');P_=Lo(th*iv('psiu')-iv('psiLq'));gm=Lo(iv('gamma'));f=lambda v:v.str(6,radius=False);ok=bool(k1>0) and bool(t>0) and bool(P_>0) and bool(gm>0)
    if tell: pr('  beta %s |L~-L_c| <= %s kappa\' >= %s t\' >= %s pi_psi >= %s gamma >= %s B_q %s'%tuple(map(f,(be,p,k1,t,P_,gm,Bq))))
    if not ok: pr('RESULT final FAIL (constants)');return False
    Y0=H(A(o['F0'])/k1+(2*c/k1).sqrt()*A(o['PF']));bR=H(be*R)
    e1=lambda s,r:H(s*(th*nq*nq+Bq)+2*r*(th*nq+bR))
    def ball(s):          # radius rho with |T_s(w)|<=rho for |w|<=rho, |s|<=s0
        y=Y0+(s*ra+s*s*bq)/t;r=H(y*(1+arb(1)/1000))
        if cfg.get('rho') and float(s)>0: r=arb(cfg['rho']);return r if H(y+e1(s,r)*r/t)<=r and e1(s,r)<t else None      # the radius of the theorem
        for _ in range(60):
            r2=H((y+e1(s,r)*r/t)*(1+arb(1)/10**6))
            if r2<=r and e1(s,r)<t: return r
            r=H(r2*(1+arb(1)/1000))
            if not r<1: return None
    best=None
    S0=cfg.get('s0',[2.**-j*m for j in range(10,30) for m in (1.,1.5)])      # one number or a list
    for s_ in (S0 if isinstance(S0,list) else [S0]):
        s=arb(s_);r,r0=ball(s),ball(arb(0))
        if r is None or r0 is None or not (e1(s,r)<t): continue
        W=lambda s,r:H((ra+th*nq*nq*r+2*s*bq+Bq*r)/Lo(t-e1(s,r)));W1,W10=W(s,r),W(arb(0),r0);W2=H((2*th*nq*W1*(nq+W1)+2*(bq+Bq*W1+bR*W1*W1))/Lo(t-e1(s,r)));ep=lambda s,r:H(th*nq*(s*psq+nps*r)+th*nq*r*nps+s*mps+2*bR*nps*r)
        neg=2*gm-(rb+ep(s,r))*W2-2*th*nq*W1*(psq+nps*W1)-2*(mps*W1+bR*nps*W1*W1);eta=Lo(neg);d1=H(psia+(th*nq*psq+mps)*r0+(ep(arb(0),r0)+rb)*W10)       # both times pi/theta
        if eta>0 and Lo(eta*s)>d1:
            ratio=float((d1/(eta*s)).upper())
            if best is None or ratio<best[0]: best=(ratio,s,r,r0,W1,W2,eta,d1)
    if best is None:
        s=arb(2.)**-17;r,r0=ball(s),ball(arb(0));pr('  no s0 works; at s0=2^-17: rho %s rho0 %s'%(r and f(r),r0 and f(r0)))
        if r is not None and r0 is not None and e1(s,r)<t: W1=H((ra+th*nq*nq*r+2*s*bq+Bq*r)/Lo(t-e1(s,r)));pr('  e1 %s W1 %s (parts: Lq %s, s %s, rho %s)'%tuple(map(f,(e1(s,r),W1,ra/t,2*s*bq/t,Bq*r/t))))
        pr('RESULT final FAIL');return False
    ratio,s,r,r0,W1,W2,eta,d1=best;s1=H(d1/eta);rs=r;psE=mx('psiF')+s1*psia+rb*rs+s1*s1*mx('gamma')+th*nq*rs*(s1*psq+nps*rs)+s1*mps*rs+bR*nps*rs*rs;ts=H(th*psE/P_);dR=H(R*ts/(1-ts));Ph=H(th*iv('psiu')-iv('psiLq'));tend=Lo(th*eta/Ph*(s-s1)**2/2);u3=Lo(A(o['u3'][0]).sqrt());ok=bool(u3>s*nq+r);dist=H(s1*nq+r)
    Rw=Lo(R*tend/(1+ts)**2)      # R(+-s0)-R* >= this
    pr('  s0 %s rho %s rho(0) %s W1 %s W2 %s ; tau\'\' <= -%s on |s|<=s0 ; |tau\'(0)| <= %s ; ratio %.4f'%(f(s),f(r),f(r0),f(W1),f(W2),f(Lo(th*eta/Ph)),f(H(th*d1/P_)),ratio));pr('  |s*| <= %s, |R*-R0| <= %s (R0 = %.12f), |u*-u0| <= %s, |u0| %s, x-dependent part >= %s, two solutions at least for R* < R <= R*+%s'%(f(s1),f(dR),R0,f(dist),f(nu),f(u3),f(Rw)))
    pr('RESULT final %s'%('OK: quadratic fold' if ok else 'FAIL'));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'strain':verify_strain,'data':verify_data,'final':final}[sys.argv[1]](cfg)
