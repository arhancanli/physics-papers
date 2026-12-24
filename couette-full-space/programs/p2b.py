"""PROGRAM 2, second part: strain (second differences), residuals on a physical grid, sup norms, existence and count in interval arithmetic (mpmath.iv). arguments: strain|solution|data|exist|count CFG"""
from p2 import *
def ptab(jm,ys): o=Y.__new__(Y);import p2a as P_;save=P_.cheb;import p2a;p2a.cheb=lambda M:(ys,[mp.mpf(1)]*len(ys));Y.__init__(o,jm,0);P_.cheb=save;return o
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
    iv=mp.iv;sm=max(float(sum(iv.mpf(float(c))*iv.mpf([mp.mpf(k)/32768,mp.mpf(k+1)/32768])**(2*i) for i,c in enumerate(cfg['s'])).b) for k in range(32768));ok&=sm<=cfg['smax']
    say('RESULT P2 strain %s: grid %dx%dx%d, eta %.4f, smallest pivot %.2e, sup s <= %.4f, %.0fs mem %.0f'%('OK' if ok else 'FAIL',Mx//2,Mz,len(ys),eta,worst,sm,time.time()-T0,mem()));return ok
def functional(lin,prods,Re,c_):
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
                    js=jl(kind,l,n,e,jt,c_)
                    if not len(js): continue
                    g=np.zeros(len(js));ga=np.zeros(len(js));c='p' if kind=='P' else 't'
                    for i,q in enumerate(comps(kind,l,n,e,c_)):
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
def supg(F,fac=16):
    """sup |F|: for the unit vector e at the maximum, e.F is a trigonometric polynomial in x, z, arccos y; second derivative <= deg^2 sup, so grid value >= sup(1-sum (deg d)^2/2)"""
    L,N,J=F.dims();d=J+2;Mx,Mz,My=fac*max(L,1),fac*max(N,1),2*(fac*d//2);ys=[mp.cos(mp.pi*k/My) for k in range(My//2+1)];T=ptab(J+1,ys);V=F.arrays(T,False,False)[0];ea=GA*4*F.arrays(T,True,False)[0].sum((1,2,3,4)).max()+1e-12;X=trig(L,Mx,Mx);Z=trig(N,Mz,Mz);b=0.
    for q in range(len(ys)):
        s=0.
        for i in range(3):
            g=np.zeros((Mx,Mz))
            for tx in (0,1):
                for tz in (0,1):
                    A=V[i,:,:,tx,tz,q]
                    if A.any(): g+=X[tx]@A@Z[tz].T
            s=s+g*g
        b=max(b,float(s.max()))
    return (math.sqrt(b)+3*ea)/(1-((L*math.pi/Mx)**2+(N*math.pi/Mz)**2+(d*math.pi/(2*My))**2)/2*(1+1e-9))*ST
def solution(cfg):
    Re,F=read(cfg['sol']);_,hi=cutfield(F,*cfg['cut']);d=Dual(2*F.dims()[2]+6)
    for k,js,g,ga in functional(F,[(1.,0,F,True,F,True)],Re,FL): d.add(k,js,g,ga)
    x,z=Field(),Field();x.t=[t for t in F.t if t[1]>0];z.t=[t for t in F.t if t[2]>0];o=dict(res=d.val(),w=sup(hi),nu=vnorm(F),nx=vnorm(x),nz=vnorm(z));json.dump(o,open(cfg['out']+'_sol2.json','w'))
    say('RESULT P2 solution OK: residual <= %.4e (rounding %.1e), sup|u_h-u_l| <= %.3e, |u_h| %.9f, x-dependent %.6f, z-dependent %.6f, %.0fs mem %.0f'%(o['res'],math.sqrt(d.b),o['w'],o['nu'],o['nx'],o['nz'],time.time()-T0,mem()))
def data(cfg):
    Re,F=read(cfg['sol']);c=CLS[cfg['cls']];nq=len(cfg['mu']);fp=read(cfg['eig'],range(2*nq),c);mu=cfg['mu'];Jm=F.dims()[2]+max(f.dims()[2] for f in fp)+10;Yt=Y(Jm+6,2*(Jm+12));o=dict(res=[],n=[vnorm(f)*ST for f in fp],s=[supg(f) for f in fp],pair={},G={},f={})
    for q in range(nq):
        for side in (0,1):
            V=fp[2*q+side];pr=[(1.,0,F,True,V,False),(1.,0,V,False,F,True)] if side==0 else [(-1.,0,F,True,V,False),(1.,1,V,False,F,True)];d=Dual(Jm);H=Func(V,Yt);A=[pick(fp[2*i+1-side]) for i in range(nq)];p=np.zeros((nq,4))
            for k,js,g,ga in functional(V,pr,Re,c):
                I=np.eye(len(js));h=H(k,js,I);ha=H(k,js,I,True);d.add(k,js,g-mu[q]*h,ga+abs(mu[q])*ha)
                for i in range(nq):
                    if k in A[i]: x=np.zeros(len(js));x[(A[i][k][0]-js[0])//2]=A[i][k][1];p[i]+=[x@(g-mu[q]*h),abs(x)@(ga+abs(mu[q])*ha),x@h,abs(x)@ha]
            o['res'].append(d.val())
            if side==0:
                for i in range(nq): o['pair']['%d%d'%(q,i)]=abs(p[i,0])+GA*ST*p[i,1];o['G']['%d%d'%(q,i)]=[p[i,2],GA*ST*p[i,3]]
            say('  P2 mode %d side %d: residual <= %.3e, pairs %s, norm %.6f, sup <= %.4f, %.0fs mem %.0f'%(q,side,d.val(),' '.join('%.1e'%abs(t) for t in p[:,0]),o['n'][2*q+side],o['s'][2*q+side],time.time()-T0,mem()))
    for q in range(nq):
        for i in range(nq):
            d=Dual(Jm)
            for k,js,g,ga in functional(Field(),[(1.,1,fp[2*i+1],False,fp[2*q],False),(-1.,0,fp[2*q],False,fp[2*i+1],False)],Re,FL): d.add(k,js,g,ga)
            o['f']['%d%d'%(q,i)]=d.val()
    json.dump(o,open(cfg['out']+'_data2.json','w'));say('RESULT P2 data OK: class %s, %d pairs, G %s, f %s, %.0fs mem %.0f'%(cfg['cls'],nq,o['G'],o['f'],time.time()-T0,mem()))
iv=mp.iv;iv.prec=120;E_=lambda v:iv.mpf(float(v));I_=lambda v:iv.mpf([mp.mpf(float(v))*(1-mp.mpf(10)**-9),mp.mpf(float(v))*(1+mp.mpf(10)**-9)]);fm=lambda v:mp.nstr(mp.mpf(v),7)
def beta2():
    pi=iv.pi;lx,lz=2*pi/E_(AX),2*pi/E_(AZ);h1,h2=iv.mpf(3)/2,iv.mpf(5)/4;s3=4/(3*iv.exp(iv.log(2*pi*pi)*2/3));A,B=lx+2*h1/3,lz+2*h2/3;f6=s3*(A*B+(2*B/h1+2*A/h2)*4/pi**2)/iv.exp(iv.log(lx*lz)/3);return iv.sqrt(2/pi)*iv.exp(iv.log(f6)*3/4)
def exist(cfg):
    assert cfg['cls']=='SSS';Re=E_(read(cfg['sol'])[0]);o=json.load(open(cfg['out']+'_sol2.json'));d=json.load(open(cfg['out']+'_data2.json'));t=(2*iv.sqrt(E_(cfg['kappa'])*E_(cfg['eta']))-4/iv.pi*Re*I_(o['w'])).a;m,th=E_(cfg['mu'][0]),E_(cfg['theta'][0]);G=E_(d['G']['00'][0])+iv.mpf([-1,1])*E_(d['G']['00'][1]);N0=m+th*G
    ok=t>0 and N0.a>0 and m.b<0
    if ok: B=th/N0*(I_(d['n'][0])+I_(d['res'][0])/t)/(-m);w=1-B*I_(d['res'][1]);ok=w.a>0
    if ok: M=(1/iv.mpf(t)+B*I_(d['n'][1]))/w;be=beta2();q=4*M*M*Re*be*I_(o['res']);ok=q.b<1;say('  P2 t (at u_h) >= %s, M <= %s, beta <= %s, q <= %s'%tuple(map(fm,(t,M.b,be.b,q.b))))
    if ok: r=2*M*I_(o['res'])/(1+iv.sqrt(1-q));rr=float(r.b)*ST;ok=rr<min(o['nx'],o['nz'])*(1-1e-6);json.dump(dict(r=rr),open(cfg['out']+'_r2.json','w'))
    say('RESULT P2 exist %s'%('OK: |u*-u_h| <= %.5e'%rr if ok else 'FAIL'));return ok
def count(cfg):
    Re=E_(read(cfg['sol'])[0]);o=json.load(open(cfg['out']+'_sol2.json'));r=iv.mpf([0,mp.mpf(cfg['r'])]);assert cfg['r']>=json.load(open(cfg['out']+'_r2.json'))['r'];c=4/iv.pi*Re;p=c*I_(o['w'])+2*Re*beta2()*r;t=2*iv.sqrt(E_(cfg['kappa'])*E_(cfg['eta']))-p.b;de=E_(cfg['delta']);mu=cfg['mu'];nq=len(mu);ok=t.a>0;say('  P2 p <= %s, t >= %s'%(fm(p.b),fm(t.a)))
    if not nq: say('RESULT P2 count %s: class %s, no eigenvalue with Re z <= %s, growth rates < %s'%('OK' if ok else 'FAIL',cfg['cls'],fm(de.mid),fm((-de/Re).b)));return ok
    d=json.load(open(cfg['out']+'_data2.json'));th=[E_(v) for v in cfg['theta']];R=[(I_(d['res'][i])+c*r*I_(d['s'][i])).b for i in range(2*nq)];low=min((E_(d['G']['%d%d'%(i,i)][0])-E_(d['G']['%d%d'%(i,i)][1])+(E_(mu[i])-de)/th[i]).a for i in range(nq));K=[(j,i) for j in range(nq) for i in range(nq)]
    off=iv.sqrt(sum([(abs(E_(d['G']['%d%d'%k][0]))+E_(d['G']['%d%d'%k][1]))**2 for k in K if k[0]!=k[1]],iv.mpf(0))) if nq>1 else iv.mpf(0);den=iv.mpf(low)-off;ok=ok and den.a>0 and min(cfg['theta'])>0
    E=iv.sqrt(sum([(I_(d['pair']['%d%d'%k])+r*I_(d['f']['%d%d'%k])+iv.mpf(R[2*k[0]])*iv.mpf(R[2*k[1]+1])/t.a)**2 for k in K],iv.mpf(0)))/den;ok=ok and all(E.b<abs(mp.mpf(m)-mp.mpf(cfg['delta'])) for m in mu);ins=len([m for m in mu if m<cfg['delta']])
    say('RESULT P2 count %s: class %s, exactly %d eigenvalue(s) with Re z <= %s, distance <= %s from one of %s (growth rate %s), all others: growth rate < %s'%('OK' if ok else 'FAIL',cfg['cls'],ins,fm(de.mid),fm(E.b),mu,fm((E/Re).b),fm((-de/Re).b)));return ok
if __name__=='__main__': cfg=json.load(open(sys.argv[2]));{'strain':strain,'solution':solution,'data':data,'exist':exist,'count':count}[sys.argv[1]](cfg)
