"""PROGRAM 2, second part: strain (second differences), residuals on a physical grid, sup norm, norms, and the fold theorem in interval arithmetic (mpmath.iv)."""
from prog2 import *
DP=1200;GA=g_(DP)      # longest path of the residuals: profile sum + two Fourier sums on the grid + two projections + quadrature + Gram product; asserted in functional()
def ptab(jm,ys): o=Y.__new__(Y);save=globals()['cheb'];import prog2;prog2.cheb=lambda M:(ys,[mp.mpf(1)]*len(ys));Y.__init__(o,jm,0);prog2.cheb=save;return o
def trig(K,m,cnt): k=np.arange(K+1);t=2*np.pi*((np.outer(np.arange(cnt),k))%m)/m;return np.stack([np.cos(t),np.sin(t)])     # [type][point,k]
def strain(cfg,fac=64):
    Re,F=read(cfg['sol']);lo,_=cutfield(F,*cfg['cut']);L,N,J=lo.dims();d=max(J+2,2*len(cfg['s'])-2);Mx=2*(fac*L//2);Mz=fac*N;My=2*(fac*d//4);lam=((2*math.pi/Mx*L)**2+(2*math.pi/Mz*N)**2+(math.pi/My*d)**2)/8*(1+1e-9)
    ys=[mp.cos(mp.pi*k/My) for k in range(My//2+1)];T=ptab(J+1,ys);V,G=lo.arrays(T,False,True);Va,Ga=lo.arrays(T,True,True);ea=GA*4*Ga.sum((2,3,4,5)).max()+1e-12;Sg=cfg['Sg'];top=Sg/(1-lam);eta=top*lam+1e-7;X=trig(L,Mx,Mx//2);Z=trig(N,Mz,Mz);s=[float(sum(mp.mpf(float(c))*t**(2*i) for i,c in enumerate(cfg['s']))) for t in ys];ok=ea<1e-8;worst=9.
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
            a=sg*D[0,0]+sh;l1=sg*D[0,1]/a;l2=sg*D[0,2]/a;d2=sg*D[1,1]+sh-a*l1*l1;m=sg*D[1,2]-a*l1*l2;d3=sg*D[2,2]+sh-a*l2*l2-m*m/d2;w=min(a.min(),d2.min(),d3.min()) if a.min()>0 and d2.min()>0 else -1.;worst=min(worst,w);ok&=bool(w>1e-6)
    iv=mp.iv;sm=max(float(sum(iv.mpf(float(c))*iv.mpf([mp.mpf(k)/32768,mp.mpf(k+1)/32768])**(2*i) for i,c in enumerate(cfg['s'])).b) for k in range(32768));ok&=sm<=cfg['smax']
    say('RESULT P2 strain %s: grid %dx%dx%d, eta %.4f, smallest pivot %.2e, sup s <= %.4f, %.0fs mem %.0f'%('OK' if ok else 'FAIL',Mx//2,Mz,len(ys),eta,worst,sm,time.time()-T0,mem()));return ok
EA=[0.];NA=400      # EA[0]: bound for |Re int e.v| / ||v||_2, e = rounding error of the product field on the grid (at most NA roundings per value)
def functional(lin,prods,Re):
    """dual coefficients g(kind,l,n,e,j)=<lin,.>+Re int f. ; f=sum sign*(A.grad)B (kind 0) or sum_i A_i grad B_i (kind 1); prods: (sign,kind,A,lamA,B,lamB)"""
    dm=[(p[2].dims(),p[4].dims()) for p in prods];L=max(a[0]+b[0] for a,b in dm);N=max(a[1]+b[1] for a,b in dm);J=max(a[2]+b[2] for a,b in dm);jt=J+6;M=2*(jt+4);assert M+1>=2*(jt+2) and M+1>=J+4+jt+2 and NA>max(max(a_[2],b_[2]) for a_,b_ in dm)+L+N+60;Yt=Y(jt,M);nx,nz=2*L+1,2*N+1;P=len(Yt.y);assert DP>max(max(a_[2],b_[2])+a_[0]+b_[0]+a_[1]+b_[1] for a_,b_ in dm)+nx+nz+P+jt+80;fh=np.zeros((3,2,2,L+1,N+1,P));fa=np.zeros((3,P));fm=np.zeros((3,P))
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
            fm[i,c]=abs(f[i]).mean((0,1))*ST
            for tx in (0,1):
                h=np.tensordot(XT[tx].T,f[i],(1,0))/nx
                for tz in (0,1): fh[i,tx,tz,:,:,c]=np.einsum('zn,lzy->lny',ZT[tz],h,optimize=True)/nz
    # the grid nx=2L+1, nz=2N+1 and the M+1 points in y integrate products of two test functions exactly, so |sum w e.v| <= ||e|| ||v||_2 with the discrete norm of e
    EA[0]=Re*ST*g_(NA)*math.sqrt(float((Yt.w*(fa**2).sum(0)).sum()));D=pick(lin)
    for l in range(L+1):
        for n in range(N+1):
            for kind in 'PT':
                for e in (0,1):
                    js=jl(kind,l,n,e,jt)
                    if not len(js): continue
                    g=np.zeros(len(js));ga=np.zeros(len(js));c='p' if kind=='P' else 't'
                    for i,q in enumerate(comps(kind,l,n,e)):
                        if q is not None: g+=Re*q[1]*(Yt.f[c+str(q[0])][js]@(Yt.w*fh[i,q[2],q[3],l,n]));ga+=Re*abs(q[1])*(Yt.a[c+str(q[0])][js]@(Yt.w*fm[i]))
                    if (kind,l,n,e) in D: j0,x=D[(kind,l,n,e)];z=np.zeros(len(js));z[(j0-js[0])//2]=x;g+=gramq(kind,js,l,n,Yt)@z;ga+=gramq(kind,js,l,n,Yt,True)@abs(z)
                    yield (kind,l,n,e),js,g,ga
class Dual:
    def __init__(S,jm): S.t=TailB(0.,0.,None,None,jm);S.a=S.b=S.e=S.c=0.;S.one=np.ones(len(S.t.Y.y))
    def add(S,k,js,g,ga): W,ep=S.t(k[0],js,k[1],k[2]);S.a+=((W@g)**2).sum();S.b+=((GA*ST*(abs(W)@ga))**2).sum();S.e=max(S.e,ep);S.c=max(S.c,np.linalg.norm(W@gramq(k[0],js,k[1],k[2],S.t.Y,False,S.one)@W.T,2))      # c: ||v||_2^2 <= c |v|^2 for the retained part of v
    def val(S): return ST*((math.sqrt(S.a)+math.sqrt(S.b))/math.sqrt(1-S.e)+EA[0]*math.sqrt(S.c)*(1+1e-3))
def sup(F):
    if not F.t: return 0.
    J=F.dims()[2];d=J+2;M=2*(6*d);ys=[mp.cos(mp.pi*k/M) for k in range(M+1)];T=ptab(J+1,ys);c=1-(math.pi*d/M)**2/8*(1+1e-9);s=0.
    for kind,l,n,e,js,x in F.t:
        g=lambda k:(abs(x@T.f[k][js]).max()+GA*(abs(x)@T.a[k][js]).max()+1e-25)/c;s+=ST*(math.hypot(g('p1')/math.sqrt(k2_(l,n)),g('p0')) if kind=='P' else g('t0'))
    return s
def sup_on_grid(F,fac=20):   # sup|F|: at the maximum of e.F the gradient vanishes and the second derivative along a segment is <= (sum degree*step)^2 times the maximum
    L,N,J=F.dims();d=J+2;Mx,Mz,My=fac*max(L,1),fac*max(N,1),2*(fac*d//4+1);b=(math.pi*L/Mx+math.pi*N/Mz+math.pi*d/(2*My))**2/2*(1+1e-9);ys=[mp.cos(mp.pi*k/My) for k in range(My//2+1)];T=ptab(J+1,ys);V=F.arrays(T,False,False)[0];er=4*GA*F.arrays(T,True,False)[0].sum((1,2,3,4)).max()+1e-20;XT,ZT=trig(L,Mx,Mx),trig(N,Mz,Mz);m=0.
    for q in range(len(ys)):
        t=0.
        for i in range(3):
            g=0.
            for tx in (0,1):
                for tz in (0,1):
                    if V[i,:,:,tx,tz,q].any(): g=g+XT[tx]@V[i,:,:,tx,tz,q]@ZT[tz].T
            t=t+g*g
        m=max(m,float(np.max(t)))
    return (math.sqrt(m)*ST+2*er)/(1-b)
def dot(F1,F2):     # inner product of V with an error bound
    A,B=pick(F1),pick(F2);J=max(F1.dims()[2],F2.dims()[2]);Yt=Y(J,2*(J+3));s=e=0.
    for k in A.keys()&B.keys():
        kind,l,n,_=k;(j1,x1),(j2,x2)=A[k],B[k];s+=x1@gramq(kind,np.r_[j1,j2],l,n,Yt)[:len(j1),len(j1):]@x2;e+=abs(x1)@gramq(kind,np.r_[j1,j2],l,n,Yt,True)[:len(j1),len(j1):]@abs(x2)
    return s,GA*ST*e
def data(cfg,ratio,pad):
    R0,F=read(cfg['sol']);q,psi=read(cfg['sol'],'q')[1],read(cfg['sol'],'psi')[1];lo,hi=cutfield(F,*cfg['cut']);qh=cutfield(q,*cfg['cut'])[1];S=Form(lo,R0,cfg['Lam']*ratio,pad);C=S.C;o=dict(eg=S.eg);del S;Jm=2*F.dims()[2]+6
    def go(name,lin,prods,X=None,blk=False):      # dual norm of a functional on ALL test functions; its value at the field X; its size on the block
        d=Dual(Jm);P=pick(X) if X is not None else {};v=ve=pf=pe=0.
        for k,js,g,ga in functional(lin,prods,R0):
            d.add(k,js,g,ga)
            if k in P: x=np.zeros(len(js));x[(P[k][0]-js[0])//2]=P[k][1];v+=x@g;ve+=GA*ST*(abs(x)@ga)
            if blk and k in C: al,c=C[k];assert (js[:len(al)]==al).all();pf+=((c@g[:len(al)])**2).sum();pe+=((GA*ST*(abs(c)@ga[:len(al)]))**2).sum()
        ve+=.65*1.01*EA[0];pe=(math.sqrt(pe)+.65*EA[0])**2;assert X is None or dot(X,X)[1]+dot(X,X)[0]<1.02
        o[name]=d.val();o[name+'_at']=[v-ve*ST,v+ve*ST]
        if blk: o['blk']=ST*(math.sqrt(pf)+math.sqrt(pe))
        say('  P2 %s: norm <= %.4e (rounding %.1e + %.1e), value %.8g +- %.1e%s, %.0fs mem %.0f'%(name,o[name],math.sqrt(d.b),EA[0]*math.sqrt(d.c),v,ve,', on the block <= %.2e'%o['blk'] if blk else '',time.time()-T0,mem()))
    Z=Field()
    go('res',F,[(1.,0,F,True,F,True)],psi,True);go('a',q,[(1.,0,F,True,q,False),(1.,0,q,False,F,True)],psi);go('b',psi,[(-1.,0,F,True,psi,False),(1.,1,psi,False,F,True)],q)
    go('second',Z,[(1.,0,q,False,q,False)],psi);go('cross',Z,[(-1.,0,q,False,psi,False),(1.,1,psi,False,q,False)],q)
    x3=Field();x3.t=[t for t in F.t if t[1]>0]
    for nm,a,b in (('FF',F,F),('qq',q,q),('ss',psi,psi),('sF',psi,F),('sq',psi,q),('hh',hi,hi),('kk',qh,qh),('LL',lo,lo),('33',x3,x3)): v,e=dot(a,b);o[nm]=[v-e,v+e]
    o.update(w=sup(hi),supq=min(sup(q),sup_on_grid(q)));json.dump(o,open(cfg['Y'].replace('_Y.npy','_data2.json'),'w'));say('RESULT P2 data OK: |u0| %.9f |q| %.9f |psi| %.9f <psi,u0> %.6f <psi,q> %.6f, sup|u0-u_l| <= %.3e, sup|q| <= %.4f, %.0fs mem %.0f'%(o['FF'][1]**.5,o['qq'][1]**.5,o['ss'][1]**.5,o['sF'][0],o['sq'][0],o['w'],o['supq'],time.time()-T0,mem()))
def final(cfg,kap,c,s0):
    """Same theorem, own arrangement: majorant functions of the arc parameter, checked for one given s0 with a common radius r for all |s|<=s0 and r0 for s=0."""
    iv=mp.iv;iv.prec=120;o=json.load(open(cfg['Y'].replace('_Y.npy','_data2.json')));R0=iv.mpf(read(cfg['sol'])[0]);e9=mp.mpf(10)**-9;I=lambda v:iv.mpf([mp.mpf(float(v))*(1-e9),mp.mpf(float(v))*(1+e9)]);J=lambda v:iv.mpf([mp.mpf(v[0])-abs(mp.mpf(v[0]))*e9,mp.mpf(v[1])+abs(mp.mpf(v[1]))*e9]);up=lambda x:iv.mpf(x.b);dn=lambda x:iv.mpf(x.a);ab=lambda v:iv.mpf(max(abs(J(v).a),abs(J(v).b)));sq=lambda v:up(iv.sqrt(iv.mpf([0,J(v).b])))
    pi=iv.pi;lx,lz=2*pi/(iv.mpf(114)/100),2*pi/iv.mpf(2.5);h1,h2=iv.mpf(3)/2,iv.mpf(5)/4;s3=4/(3*iv.exp(iv.log(2*pi*pi)*2/3));A,B=lx+2*h1/3,lz+2*h2/3;f6=s3*(A*B+(2*B/h1+2*A/h2)*4/pi**2)/iv.exp(iv.log(lx*lz)/3);beta=iv.sqrt(2/pi)*iv.exp(iv.log(f6)*3/4)
    th=iv.mpf(cfg['theta']);k,cc=I(kap),I(c)*I(1+3*o['eg'])**2;nq,ns=sq(o['qq']),sq(o['ss']);N=R0*beta;G=4/pi*R0*I(o['supq'])
    dL=up(4/pi*R0*I(o['w'])+I(o['a'])*nq+th*(sq(o['hh'])*nq+sq(o['LL'])*sq(o['kk'])));k1=dn(k-dL-2*cc*dL*dL);t1=dn((iv.sqrt(1+4*cc*k)-1)/(2*cc)-dL);sF,sa=J(o['sF']),J(o['a_at']);D=th*sF-sa;g2=2*dn(J(o['second_at']));good=k1.a>0 and t1.a>0 and D.a>0 and g2.a>0;f=lambda v:mp.nstr(mp.mpf(v.b),7);fl=lambda v:mp.nstr(mp.mpf(v.a),7)
    say('  P2 beta %s, |L~-L_c| <= %s, kappa1 >= %s, t1 >= %s, <psi,p> in [%s,%s], 2 gamma >= %s'%(f(beta),f(dL),fl(k1),fl(t1),fl(D),f(D),fl(g2)))
    if not good: say('RESULT P2 final FAIL (constants)');return False
    y0=I(o['res'])/k1+iv.sqrt(2*cc/k1)*I(o['blk']);lip=lambda s,r:up(s*(th*nq**2+G)+2*r*(th*nq+N));sb=iv.mpf(s0);z0=iv.mpf(0)
    def radius(s):
        y=y0+(s*I(o['a'])+s*s*I(o['second']))/t1;r=up(y*(1+iv.mpf(10)**-3))
        if cfg.get('rho') and s.b>0: r=iv.mpf(cfg['rho']);return r if up(y+lip(s,r)*r/t1).b<=r.a and lip(s,r).b<t1.a else None      # the radius of the theorem
        for _ in range(200):
            z=up(y+lip(s,r)*r/t1)
            if z.b<=r.a and lip(s,r).b<t1.a: return up(r)
            r=up(z*(1+iv.mpf(10)**-4))
            if r.b>1: return None
    r,r0=radius(sb),radius(z0)
    if r is None or r0 is None: say('RESULT P2 final FAIL (no ball)');return False
    g=lambda s,r:dn(t1-lip(s,r));w1=lambda s,r:up((I(o['a'])+th*nq*nq*r+2*s*I(o['second'])+G*r)/g(s,r));a1,a0=w1(sb,r),w1(z0,r0);a2=up(2*(th*nq*a1*(nq+a1)+I(o['second'])+G*a1+N*a1*a1)/g(sb,r));mc,psq=I(o['cross']),ab(o['sq'])
    fe=lambda s,r:up(th*nq*(s*psq+ns*r)+th*nq*r*ns+s*mc+2*N*ns*r);rb=I(o['b']);cur=dn(g2-(rb+fe(sb,r))*a2-2*th*nq*a1*(psq+ns*a1)-2*(mc*a1+N*ns*a1*a1));sl=up(ab(o['a_at'])+(th*nq*psq+mc)*r0+(fe(z0,r0)+rb)*a0)
    say('  P2 s0 %s r %s r0 %s |w\'| <= %s |w\'\'| <= %s ; -tau\'\' pi/theta >= %s ; |tau\'(0)| pi/theta <= %s'%(f(sb),f(r),f(r0),f(a1),f(a2),fl(cur),f(sl)))
    ok=cur.a>0 and (cur*sb).a>sl.b
    if ok:
        st=up(sl/cur);tt=up(th/dn(D)*(ab(o['res_at'])+st*ab(o['a_at'])+rb*r+st**2*ab(o['second_at'])+th*nq*r*(st*psq+ns*r)+st*mc*r+N*ns*r*r));ok=(sb*nq+r).b<mp.sqrt(o['33'][0])*(1-e9)
        say('  P2 |s*| <= %s, |R*/R0-1| <= %s, |R*-R0| <= %s with R0 = %.12f, |u*-u0| <= %s, two solutions up to R*+%s'%(f(st),f(tt/(1-tt)),f(R0*tt/(1-tt)),float(R0.a),f(st*nq+r),fl(R0*th*cur/up(D)*(sb-st)**2/2/(1+tt)**2)))
    say('RESULT P2 final %s'%('OK: quadratic fold' if ok else 'FAIL'));return ok
if __name__=='__main__':
    cfg=json.load(open(sys.argv[2]));kap,c,ratio,pad=[float(t) for t in sys.argv[3:7]];s0=float(sys.argv[7]) if len(sys.argv)>7 else 0.
    {'strain':lambda:strain(cfg),'data':lambda:data(cfg,ratio,int(pad)),'final':lambda:final(cfg,kap,c,s0)}[sys.argv[1]]()
