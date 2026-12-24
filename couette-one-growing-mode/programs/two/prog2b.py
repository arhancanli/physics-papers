"""PROGRAM 2, second part: strain (second differences), residuals on a physical grid, sup norm, final inequality in interval arithmetic (mpmath.iv)."""
from prog2 import *
def ptab(jm,ys): o=Y.__new__(Y);save=globals()['cheb'];import prog2;prog2.cheb=lambda M:(ys,[mp.mpf(1)]*len(ys));Y.__init__(o,jm,0);prog2.cheb=save;return o
def trig(K,m,cnt): k=np.arange(K+1);t=2*np.pi*((np.outer(np.arange(cnt),k))%m)/m;return np.stack([np.cos(t),np.sin(t)])     # [type][point,k]
def strain(cfg,fac=36):
    Re,F=read(cfg['sol']);lo,_=cutfield(F,*cfg['cut']);L,N,J=lo.dims();d=max(J+2,2*len(cfg['s'])-2);Mx=2*(fac*L//2);Mz=fac*N;My=2*(fac*d//4);lam=((2*math.pi/Mx*L)**2+(2*math.pi/Mz*N)**2+(math.pi/My*d)**2)/8*(1+1e-9)
    ys=[mp.cos(mp.pi*k/My) for k in range(My//2+1)];T=ptab(J+1,ys);V,G=lo.arrays(T,False,True);Va,Ga=lo.arrays(T,True,True);ea=GA*4*Ga.sum((2,3,4,5)).max()+1e-12;Sg=3.4;top=Sg/(1-lam);eta=top*lam+1e-7;X=trig(L,Mx,Mx//2);Z=trig(N,Mz,Mz);s=[float(sum(mp.mpf(float(c))*t**(2*i) for i,c in enumerate(cfg['s']))) for t in ys];ok=ea<1e-8;worst=9.
    for q in range(len(ys)):
        g=np.zeros((3,3,Mx//2,Mz))
        for i in range(3):
            for k in range(3):
                for tx in (0,1):
                    for tz in (0,1):
                        A=G[i,k,:,:,tx,tz,q]
                        if A.any(): g[i,k]+=X[tx]@A@Z[tz].T
        D=.5*(g+g.transpose(1,0,2,3))
        for sg,sh in ((1.,s[q]-eta),(-1.,Sg-1e-7-s[q])):
            a=sg*D[0,0]+sh;l1=sg*D[0,1]/a;l2=sg*D[0,2]/a;d2=sg*D[1,1]+sh-a*l1*l1;m=sg*D[1,2]-a*l1*l2;d3=sg*D[2,2]+sh-a*l2*l2-m*m/d2;w=min(a.min(),d2.min(),d3.min());worst=min(worst,w);ok&=bool(w>1e-6)
    iv=mp.iv;sm=max(float(sum(iv.mpf(float(c))*iv.mpf([mp.mpf(k)/3000,mp.mpf(k+1)/3000])**(2*i) for i,c in enumerate(cfg['s'])).b) for k in range(3000));ok&=sm<=cfg['smax']
    say('RESULT P2 strain %s: grid %dx%dx%d, eta %.4f, smallest pivot %.2e, sup s <= %.4f, %.0fs mem %.0f'%('OK' if ok else 'FAIL',Mx//2,Mz,len(ys),eta,worst,sm,time.time()-T0,mem()));return ok
def functional(lin,prods,Re):
    """dual coefficients g(kind,l,n,e,j)=<lin,.>+Re int f. ; f=sum sign*(A.grad)B (kind 0) or sum_i A_i grad B_i (kind 1); prods: (sign,kind,A,lamA,B,lamB)"""
    dm=[(p[2].dims(),p[4].dims()) for p in prods];L=max(a[0]+b[0] for a,b in dm);N=max(a[1]+b[1] for a,b in dm);J=max(a[2]+b[2] for a,b in dm);jt=J+6;M=2*((J+4+jt+3)//2);Yt=Y(jt,M);nx,nz=2*L+1,2*N+1;P=len(Yt.y);fh=np.zeros((3,2,2,L+1,N+1,P));fa=np.zeros((3,P));tr={}
    ar=[(sg,kd,A.arrays(Yt,False,la)[0],B.arrays(Yt,False,lb)[1],A.arrays(Yt,True,la)[0].sum((1,2,3,4)),B.arrays(Yt,True,lb)[1].sum((2,3,4,5))) for sg,kd,A,la,B,lb in prods]
    XT,ZT=trig(L,nx,nx),trig(N,nz,nz)
    def phys(A,c):   # A[l,n,tx,tz,y] on the grid for the slice c
        o=np.zeros((nx,nz,c.stop-c.start))
        for tx in (0,1):
            for tz in (0,1):
                a=A[:,:,tx,tz,c]
                if a.any(): o+=np.tensordot(XT[tx][:,:a.shape[0]],np.einsum('zn,lny->lzy',ZT[tz][:,:a.shape[1]],a,optimize=True),(1,0))
        return o
    for sg,kd,V,G,Va,Ga in ar: fa+=np.einsum('dy,diy->iy',Va,Ga) if kd==0 else np.einsum('iy,diy->dy',Va,Ga)
    for y0 in range(0,P,12):
        c=slice(y0,min(P,y0+12));f=np.zeros((3,nx,nz,c.stop-c.start))
        for sg,kd,V,G,_,_ in ar:
            v=[phys(V[i],c) for i in range(3)]
            for d in range(3):
                for i in range(3):
                    h=phys(G[d,i],c)
                    if kd==0: f[i]+=sg*v[d]*h
                    else: f[d]+=sg*v[i]*h
        for i in range(3):
            for tx in (0,1):
                h=np.tensordot(XT[tx].T,f[i],(1,0))/nx
                for tz in (0,1): fh[i,tx,tz,:,:,c]=np.einsum('zn,lzy->lny',ZT[tz],h,optimize=True)/nz
    D=pick(lin)
    for l in range(L+1):
        for n in range(N+1):
            for kind in 'PT':
                for e in (0,1):
                    js=jl(kind,l,n,e,jt)
                    if not len(js): continue
                    g=np.zeros(len(js));ga=np.zeros(len(js));c='p' if kind=='P' else 't'
                    for i,q in enumerate(comps(kind,l,n,e)):
                        if q is not None: g+=Re*q[1]*(Yt.f[c+str(q[0])][js]@(Yt.w*fh[i,q[2],q[3],l,n]));ga+=Re*abs(q[1])*(Yt.a[c+str(q[0])][js]@(Yt.w*fa[i]))
                    if (kind,l,n,e) in D: j0,x=D[(kind,l,n,e)];z=np.zeros(len(js));z[(j0-js[0])//2]=x;g+=gramq(kind,js,l,n,Yt)@z;ga+=gramq(kind,js,l,n,Yt,True)@abs(z)
                    yield (kind,l,n,e),js,g,ga
class Dual:
    def __init__(S,jm): S.t=TailB(0.,0.,None,None,jm);S.a=S.b=S.e=0.
    def add(S,k,js,g,ga): W,ep=S.t(k[0],js,k[1],k[2]);S.a+=((W@g)**2).sum();S.b+=((GA*ST*(abs(W)@ga))**2).sum();S.e=max(S.e,ep)
    def val(S): return ST*(math.sqrt(S.a)+math.sqrt(S.b))/math.sqrt(1-S.e)
def vnorm(F):
    s=0.;Yt=Y(60,130)
    for kind,l,n,e,js,x in F.t: s+=x@gramq(kind,js,l,n,Yt)@x
    return math.sqrt(s)
def sup(F):
    if not F.t: return 0.
    J=F.dims()[2];d=J+2;M=2*(6*d);ys=[mp.cos(mp.pi*k/M) for k in range(M+1)];T=ptab(J+1,ys);c=1-(math.pi*d/M)**2/8*(1+1e-9);s=0.
    for kind,l,n,e,js,x in F.t:
        g=lambda k:(abs(x@T.f[k][js]).max()+GA*(abs(x)@T.a[k][js]).max()+1e-25)/c;s+=ST*(math.hypot(g('p1')/math.sqrt(k2_(l,n)),g('p0')) if kind=='P' else g('t0'))
    return s
def data(cfg,ratio,pad):
    Re,F=read(cfg['sol']);lo,hi=cutfield(F,*cfg['cut']);q,psi,a,b=read(cfg['low'],(1,2,3,4));S=Form(lo,Re,cfg['Lam']*ratio,pad);C=S.C;eg=S.eg;del S;Jm=2*F.dims()[2]+6;d=Dual(Jm);P=pick(psi);pf=pe=ps=pse=0.;o={}
    for k,js,g,ga in functional(F,[(1.,0,F,True,F,True)],Re):
        d.add(k,js,g,ga)
        if k in C: al,c=C[k];assert (js[:len(al)]==al).all();pf+=((c@g[:len(al)])**2).sum();pe+=((GA*ST*(abs(c)@ga[:len(al)]))**2).sum()
        if k in P: x=np.zeros(len(js));x[(P[k][0]-js[0])//2]=P[k][1];ps+=x@g;pse+=GA*ST*(abs(x)@ga)
    o.update(delta=d.val(),PF=ST*(math.sqrt(pf)+math.sqrt(pe)),psiF=ST*(abs(ps)+pse));say('  P2 residual: delta <= %.3e (rounding %.1e), on the block <= %.2e, |<psi,F>| <= %.2e, %.0fs mem %.0f'%(o['delta'],math.sqrt(d.b),o['PF'],o['psiF'],time.time()-T0,mem()))
    for nm,lin,pr,H,V in (('a',q,[(1.,0,F,True,q,False),(1.,0,q,False,F,True)],a,P),('b',psi,[(-1.,0,F,True,psi,False),(1.,1,psi,False,F,True)],b,pick(q))):
        H=pick(H);d,dh=Dual(Jm),Dual(Jm);m=me=0.
        for k,js,g,ga in functional(lin,pr,Re):
            h=np.zeros(len(js))
            if k in H: h[(H[k][0]-js[0])//2]=H[k][1]
            if k in V: x=np.zeros(len(js));x[(V[k][0]-js[0])//2]=V[k][1];m+=x@g;me+=GA*ST*(abs(x)@ga)
            d.add(k,js,g-h,ga+abs(h));dh.add(k,js,h,abs(h))
        o.update({'r_'+nm:d.val(),'n_'+nm:dh.val(),'mu_'+nm:[m-me*ST,m+me*ST]});say('  P2 %s: |%s^| <= %.6f, |%s-%s^| <= %.2e, mu %.9f +- %.1e, %.0fs mem %.0f'%(nm,nm,o['n_'+nm],nm,nm,o['r_'+nm],m,me,time.time()-T0,mem()))
    x3=Field();x3.t=[t for t in F.t if t[1]>0];o.update(nq=vnorm(q)*ST,npsi=vnorm(psi)*ST,nu=vnorm(F),nu3=vnorm(x3),w=sup(hi),eg=eg);json.dump(o,open(cfg['Y'].replace('_Y.npy','_data2.json'),'w'));say('RESULT P2 data OK: |u_h| %.9f, x-dependent part %.6f, sup|u_h-u_l| <= %.3e, |q| %.6f |psi| %.6f, %.0fs mem %.0f'%(o['nu'],o['nu3'],o['w'],o['nq'],o['npsi'],time.time()-T0,mem()))
def final(cfg,kap,c):
    iv=mp.iv;iv.prec=120;o=json.load(open(cfg['Y'].replace('_Y.npy','_data2.json')));Re=iv.mpf(read(cfg['sol'])[0]);I=lambda v:iv.mpf([mp.mpf(float(v))*(1-mp.mpf(10)**-9),mp.mpf(float(v))*(1+mp.mpf(10)**-9)]);pi=iv.pi;lx,lz=2*pi/(iv.mpf(114)/100),2*pi/iv.mpf(2.5);h1,h2=iv.mpf(3)/2,iv.mpf(5)/4
    s3=4/(3*iv.exp(iv.log(2*pi*pi)*2/3));A,B=lx+2*h1/3,lz+2*h2/3;f6=s3*(A*B+(2*B/h1+2*A/h2)*4/pi**2)/iv.exp(iv.log(lx*lz)/3);beta=iv.sqrt(2/pi)*iv.exp(iv.log(f6)*3/4);th=I(cfg['theta']);k,cc=I(kap),I(c)*I(1+3*o['eg'])**2
    p=I(o['w'])*Re*4/pi;p1=p+th*(I(o['r_a'])*(I(o['n_b'])+I(o['r_b']))+I(o['n_a'])*I(o['r_b']));k1=k-p1-2*cc*p1*p1;t1=(iv.sqrt(1+4*cc*k)-1)/(2*cc)-p1;m=iv.mpf([max(o['mu_a'][0],o['mu_b'][0])-1e-14,min(o['mu_a'][1],o['mu_b'][1])+1e-14]);X=th/(1+th*m)
    y=I(o['delta'])/k1+iv.sqrt(2*cc/k1)*I(o['PF'])+X*I(o['nq'])*I(o['psiF']);C2=Re*beta*(1/t1+X*I(o['nq'])*I(o['npsi']));z=4*y*C2;f=lambda v:mp.nstr(mp.mpf(v.b),7);ok=k1.a>0 and t1.a>0 and m.a>0 and z.b<1;say('  P2 upper ends: beta %s p %s p1 %s Y %s C2 %s 4YC2 %s ; lower ends: kappa1 %s t1 %s'%(f(beta),f(p),f(p1),f(y),f(C2),f(z),mp.nstr(mp.mpf(k1.a),7),mp.nstr(mp.mpf(t1.a),7)))
    if ok: r=2*y/(1+iv.sqrt(1-z));ok=r.b<o['nu3']*(1-1e-6);say('  P2 radius of existence %s, uniqueness %s, wall shear %.8f +- %s'%(f(r),mp.nstr(mp.mpf((1/(2*C2)).a),7),1+o['nu']**2/2,f(r*I(o['nu'])+r*r/2)))
    say('RESULT P2 final %s'%('OK' if ok else 'FAIL'));return ok
if __name__=='__main__':
    cfg=json.load(open(sys.argv[2]));kap,c,ratio,pad=[float(t) for t in sys.argv[3:7]]
    {'strain':lambda:strain(cfg),'data':lambda:data(cfg,ratio,int(pad)),'final':lambda:final(cfg,kap,c)}[sys.argv[1]]()
