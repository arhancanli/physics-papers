# Exact diagonalisation of small tori, floating point: the inequalities of the sections on higher densities and on large repulsion.  Illustration, no part of the proof.  No cut-off in the occupation numbers.
# Directions of length 2 carry two bonds per pair, as in the sum over x and e.
import sys,itertools,time,numpy as np,scipy.sparse as sp,scipy.sparse.linalg as sla
rng=np.random.default_rng(5);import os;M_=os.path.dirname(os.path.abspath(__file__));stat={}
def rec(name,slack,info):  # slack must be >= -tol
    a=stat.setdefault(name,[0,9e9,None]);a[0]+=1
    if slack<a[1]: a[1]=slack;a[2]=info
def basis(V,N):
    out=np.zeros((1,0),dtype=np.int8);rem=np.array([N])
    for i in range(V-1):
        k=rem+1;ix=np.repeat(np.arange(len(rem)),k);n=np.arange(k.sum())-np.repeat(np.cumsum(k)-k,k);out=np.c_[out[ix],n.astype(np.int8)];rem=rem[ix]-n
    return np.c_[out,rem.astype(np.int8)]
class Sec:
    def __init__(s,V,N):
        s.o=basis(V,N).astype(np.int64);s.w=(23**np.arange(V)).astype(np.int64) if V<13 else (13**np.arange(V)).astype(np.int64);c=s.o@s.w;q=np.argsort(c);s.o=s.o[q];s.c=c[q];s.D=len(c)
    def idx(s,c): return np.searchsorted(s.c,c)
PAR=[]
for t,d in (('A0',3),('B',3),('C',3),('F',3),('E1',3),('G2',2),('G3',2)):
    for l in open(f'{M_}/trees/{t}.tree'):
        w=l.split()
        if w[0]=='L': PAR.append((d,)+tuple(float(x) for x in w[1:6]))
def lanc(H,v,m=90):
    n=np.linalg.norm(v)
    if n<1e-13: return np.zeros(1),np.zeros(1)
    Qs=[v/n];a=[];b=[]
    for j in range(min(m,H.shape[0])):
        w=H@Qs[-1];a.append(np.vdot(Qs[-1],w).real)
        for _ in range(2):
            for q in Qs: w=w-np.vdot(q,w)*q
        x=np.linalg.norm(w)
        if x<1e-9 or j==m-1: break
        b.append(x);Qs.append(w/x)
    e,U=np.linalg.eigh(np.diag(a)+np.diag(b[:len(a)-1],1)+np.diag(b[:len(a)-1],-1));return e,U[0]**2*n*n
def system(sh,N,Us,npar=25,full=True):
    V=int(np.prod(sh));d=len(sh);S=[Sec(V,N+j) for j in(-1,0,1)];xs=list(itertools.product(*[range(l) for l in sh]));ix={x:i for i,x in enumerate(xs)}
    nb=[(ix[x],ix[tuple((x[j]+(j==e))%sh[j] for j in range(d))],e) for x in xs for e in range(d)]
    def T(s):
        A=sp.csr_matrix((s.D,s.D))
        for x,y,e in nb: q=(s.o[:,y]>0);i=np.nonzero(q)[0];j=s.idx(s.c[i]-s.w[y]+s.w[x]);A=A+sp.csr_matrix((-np.sqrt(s.o[i,y]*(s.o[i,x]+1.)),(j,i)),shape=(s.D,s.D))
        return (A+A.T).tocsr()
    Ts=[T(s) for s in S];Ks=[(s.o*(s.o-1)//2).sum(1).astype(float) for s in S]
    def an(up,x,kind): # a_x (kind a), L_x, R_x, or C for level n: from sector up to up-1
        s,t=S[up],S[up-1];n=s.o[:,x];q={'a':n>0,'L':n==1,'R':n>1,'2':n==2}[kind];i=np.nonzero(q)[0];return sp.csr_matrix((np.sqrt(n[i]),(t.idx(s.c[i]-s.w[x]),i)),shape=(t.D,s.D))
    AL={(k,x):an(1,x,k) for k in 'LR2' for x in range(V)};AU={(k,x):an(2,x,k) for k in 'LR' for x in range(V)};iso=len(set(sh))==1;v0=[None]*3;o=S[1].o
    for U in Us:
        H=[t+sp.diags(U*k) for t,k in zip(Ts,Ks)];E=[];g=[]
        for h in H: w,v=sla.eigsh(h,1,which='SA',tol=1e-13);E.append(w[0]);g.append(v[:,0])
        psi=np.abs(g[1]);psi/=np.linalg.norm(psi);rho=N/V;info=(sh,N,U);rec('convexity',E[0]+E[2]-2*E[1],info);pr=psi**2;mu=rng.uniform(E[1]-E[0],E[2]-E[1])
        k2=(pr*Ks[1]).sum()/V;p=[(pr*(o[:,0]==k)).sum() for k in range(N+1)]+[0,0];z=p[0]-p[1];rb=z-1+2*rho
        rec('rbar<=3k2',3*k2-rb,info);rec('rbar>=0',rb,info)
        Lp=[AL['L',x]@psi for x in range(V)];Rp=[AL['R',x]@psi for x in range(V)];Lc=[AU['L',x].T@psi for x in range(V)];Rc=[AU['R',x].T@psi for x in range(V)]
        g1=[];g2=[];g3=[];ze=[];ff=[];q=[[] for _ in range(4)]
        D0=np.where(o==0,1,np.where(o==1,-1,0))
        for e in range(d):
            y=nb[e][1];g1.append(Lp[0]@Lp[y]);g2.append(Lp[0]@Rp[y]);g3.append(Rp[0]@Rp[y]);ze.append((pr*D0[:,0]*D0[:,y]).sum());i=np.nonzero((o[:,0]==0)&(o[:,y]==2))[0];j=S[1].idx(S[1].c[i]+2*S[1].w[0]-2*S[1].w[y]);ff.append(2*(psi[i]*psi[j]).sum())
        g1,g2,g3,ze,ff=map(np.array,(g1,g2,g3,ze,ff));Ge=g1+2*g2+g3;G=Ge.mean();h=2*g1+3*g2+g3;R1=AL['2',0]@psi;hx_=np.array([2*(g1[e]+g2[e])+R1@(Lp[nb[e][1]]+Rp[nb[e][1]]) for e in range(d)]);rec('h exact<=2g1+3g2+g3',(h-hx_).min(),info);rec('E=-2dG+U k2',1e-9-abs(E[1]/V+2*d*G-U*k2),info)
        for e in range(d):
            rec('NN: zeta (1-2rho)^2-4G^2-9k2',ze[e]-((1-2*rho)**2-4*Ge[e]**2-9*k2),info);rec('zeta 1-4rho',ze[e]-(1-4*rho),info);rec('zeta 1-4(1-rho+k2)-2k2',ze[e]-(1-4*(1-rho+k2)-2*k2),info);rec('zeta+f<=1',1-ze[e]-ff[e],info)
            rec('G<=1-rho+3k2+2sqrt(2k2 rho)',1-rho+3*k2+2*np.sqrt(2*k2*rho)-Ge[e],info);rec('g1<=min',min(1-rho+k2,rho)-g1[e],info);rec('h<=1.5G+min/2',1.5*Ge[e]+.5*min(1-rho+k2,rho)-h[e],info)
        for y in range(1,V): # (NN) and (P) for all pairs
            for n in (0,1,2):
                hx,hy,lx,ly=(o[:,0]==n+1),(o[:,y]==n+1),(o[:,0]==n),(o[:,y]==n);i=np.nonzero(lx&hy)[0];j=S[1].idx(S[1].c[i]+S[1].w[0]-S[1].w[y]);cc=(psi[i]*psi[j]).sum();m=lambda a,b:(pr*(a&b)).sum();rec('(P) n=%d'%n,m(hx,hy)*m(lx,ly)-m(hx,ly)*m(lx,hy)+cc*cc,info)
            rec('NN',(pr*o[:,0]*o[:,y]).sum()-rho**2+((Lp[0]+Rp[0])@(Lp[y]+Rp[y]))**2,info)
        ps={}
        for k in itertools.product(*[range(l) for l in sh]):
            kk=tuple(min(a,l-a) for a,l in zip(k,sh));kk=tuple(sorted(kk)) if iso else kk;ps[kk]=ps.get(kk,0)+1
        P=[];HL,HU=H[0],H[2]
        for kk,mult in ps.items():
            pv=2*np.pi*np.array(kk)/np.array(sh);C=np.cos(pv).mean();w=(np.sin(pv)**2).sum();w=0 if w<1e-20 else w;ph=np.exp(-1j*np.array([np.dot(pv,x) for x in xs]))/np.sqrt(V)
            if np.abs(ph.imag).max()<1e-12: ph=ph.real
            l=sum(a*b for a,b in zip(ph,Lp));r=sum(a*b for a,b in zip(ph,Rp));lc=sum(a.conjugate()*b for a,b in zip(ph,Lc));rc=sum(a.conjugate()*b for a,b in zip(ph,Rc))
            ed,wd=lanc(HL,l+r);eu,wu=lanc(HU,lc+rc);Q=(wu[:,None]*wd[None,:]/(eu[:,None]-E[1]+ed[None,:]-E[1])).sum()
            q2=lambda A,v,s:np.vdot(v,A@v).real-(E[1]+s*mu)*np.vdot(v,v).real;cr=lambda v,w,A,s:np.vdot(v,A@w).real-(E[1]+s*mu)*np.vdot(v,w).real
            MM=np.array([[q2(HU,lc,1)+q2(HL,l,-1),cr(lc,rc,HU,1)+cr(r,l,HL,-1)],[0,q2(HU,rc,1)+q2(HL,r,-1)]]);A11,A22,A12=np.vdot(l,l).real,np.vdot(r,r).real,np.vdot(l,r).real
            P.append(dict(m=mult,C=C,w=w,Q=Q,A=(A11,A12,A22),M=lambda th,MM=MM:MM[0,0]+2*th*MM[0,1]+th*th*MM[1,1],cos=np.cos(pv)))
        s=lambda f:sum(x['m']*f(x) for x in P)/V
        rec('sum A12=0',1e-10-abs(s(lambda x:x['A'][1])),info);rec('sum A22<=2k2',2*k2-s(lambda x:x['A'][2]),info);rec('sum C gamma=G',1e-9-abs(s(lambda x:x['C']*(x['A'][0]+2*x['A'][1]+x['A'][2]))-G),info)
        tw=s(lambda x:x['w']*x['Q'])
        if tw>0: rec('TW',(d/4*G-tw)/G,info)
        zeL=max(1-4*rho,1-4*(1-rho+k2)-2*k2,(1-2*rho)**2-4*G*G-9*k2,-1);hB=min(2*G,1.5*G+.5*min(1-rho+k2,rho))
        def MB(x,th): u=1-th;zt=z+th*th*(1-z);return -mu*zt+2*th*th*U*rho+2*d*u*u*hB-2*d*x['C']*(th*th+2*th*u*z+u*u*(zeL if x['C']>=0 else 1))
        for x in P:
            for th in (0,.1,.4,.75,1):
                u=1-th;zt=z+th*th*(1-z);D=z+th*(1-z);ex=-mu*zt+2*th*th*U*rho+2*u*u*hx_.sum()-2*(x['cos']*(th*th+2*th*u*z+u*u*(ze+ff))).sum();rec('M_p formula exact',1e-7*(1+U)-abs(ex-x['M'](th)),info)
                if iso: rec('M_p<=bound',MB(x,th)-x['M'](th),info)
                a,b,c=x['A'];B=a+2*th*b+th*th*c;Y=a+(1+th)*b+th*c;Mx=x['M'](th);t=Y*(Y+D)/(Mx*max(B,B+zt)+1e-300);rec('Q>=trial',(x['Q']-(2*t*Y*(Y+D)-t*t*Mx*max(B,B+zt)))/(x['Q']+1e-9),info)
        if iso:
          ch=[PAR[i] for i in rng.integers(len(PAR),size=npar)]+[(d,rng.uniform(-.1,.9),rng.uniform(.02,1.2),rng.uniform(.5,6),0.,0.) for _ in range(5)]
          for (dd,c0,la,n,sv,th) in ch:
            la=la*dd/d
            if th<1 and sv==0. and th==0. and rng.random()<.5: th=rng.uniform(0,.8);sv=rng.uniform(-.8,.2)
            u=1-th;sg=sv*u;nu=u*u*n+2*sv*th*u
            if th==1: sg=nu=0
            if th<1 and (n<=(1-c0)*1.001 or n-2*sv<=1e-3 or n-sv<=0 or nu<0): continue
            zt=z+th*th*(1-z);D=z+th*(1-z);tot=0.
            for x in P:
                e=x['C']-c0;a,b,c=x['A'];gam=a+2*b+c;br=e*gam-2*sg*b-nu*c-la*x['w']*x['Q'];M=max(MB(x,th),1e-12);N_=n-2*sv;cand=[]
                if x['w']>0:
                    be=(N_*np.array([1e-4,.003,.03,.1,.3,.6,.9,.98]) if th<1 else max(abs(e),.05)*np.array([.01,.1,.5,1,3,10]));k=np.sqrt(be*4*la*x['w']/M);l=2*(n-sv)-2*np.sqrt((n-e)*(N_-be)) if th<1 else e+be;bd=be*max(zt,0)+np.maximum(l-k*D,0)**2/(4*k)
                    for v in bd: rec('bracket<=(3)',v-br,info+(x['C'],th))
                    cand+=list(bd)
                    if th<1 and sv*sv+e*N_<=0 and zt<=0: v=-zt*(sv*sv+e*N_)/(n-e);rec('bracket<=(4)',v-br,info);cand.append(v)
                    if th<1 and sv*sv+e*N_<=0 and z<-.02:
                        az=-z;ML=max(MB(x,0),0);DD=zeL if x['C']>=0 else 1.;MR=2*U*rho-mu*(1-z)+2*d*hB-2*d*x['C']*(1-2*z+DD)
                        rec('M_R<=bound',MR-x['M'](1)-x['M'](0)+2*0+0*MR if False else MR-(x['M'](2)-2*x['M'](1)+x['M'](0))/2,info)
                        for t in np.array([.05,.2,.5,.8,1.])*(1+az)*az/max((ML*(1+az)/az+MR),1e-9):
                            lw=la*x['w'];gg=e-sg-lw*t
                            if nu-e<=0 or e+gg*gg/(nu-e)>0: continue
                            Rq=az*(nu-e)-lw*t*t*ML/az;Pq=az*gg-t*lw*(1+az)
                            if Rq<=0: continue
                            v=max(az*(2*sg-nu),az*e-2*t*lw*(1+az)+lw*t*t/az*(ML*(1+az)/az+MR)+Pq*Pq/Rq);rec('Proposition 8.3',v-br,info);cand.append(v)
                    if th<1 and sv*sv+e*N_<=0: cand.append(0.) if zt>0 else None
                    tot+=x['m']*min(cand)
                else:
                    Y=a+(1+th)*b+th*c;l0=(e if th==1 else 2*(n-sv)-2*np.sqrt((n-e)*N_));v=max(l0,0)*Y;rec('w=0 bracket<=l0 Y',v-br,info);tot+=x['m']*v
            lhs=G*(1-la*d/4)-c0*rho-2*nu*k2;rec('complete inequality (8.2)',(tot/V-lhs),info+(round(c0,3),round(la,3),round(n,3),round(sv,3),round(th,3)))
if __name__=='__main__':
    t0=time.time()
    for sh,N,Us in (((2,2,2),6,(3,12,21,60,400)),((2,2,2),7,(4,16,30,120)),((2,2,2),8,(2,9,15,21,26,30,45,120)),((2,2,2),9,(6,16,30,100)),((3,3),5,(4,20,200)),((3,3),8,(5,16.7,60)),((3,3),9,(3,10,16.7,40)),((6,),5,(1,4,20)),((6,),6,(2,3.4,8,40)),((6,),7,(3,12)),((7,),7,(5,)),((2,2,3),6,(8,40)),((3,3,3),3,(5,50))):
        system(sh,N,Us);print(sh,N,'done %.0f s'%(time.time()-t0),flush=True)
    for k,v in stat.items(): print('%-34s tests %6d  smallest slack %+.3e  at %s'%(k,v[0],v[1],v[2]))
    bad=[k for k,v in stat.items() if v[1]<-1e-7]; print('violations',bad); print('RESULT exact_higher','OK' if not bad else 'FAIL')
