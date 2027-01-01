# Phonon frequencies W >= W_a: lower bounds of F_kl(W), 1<=k<=l<=N, for every profile 0<=Delta<=D (units 2 pi T_c = 1).
# Quadrature: NG-point Gauss per segment, every integrand analytic in the Bernstein ellipse rho=3 (see the paper, Lemma Q); all component
# integrals have positive integrands, so their rounding errors are relative; allowances are added at the end (QA, RA).
import sys,json,time,resource,numpy as np
from flint import arb,ctx
ctx.prec=100
NG=14
_r=[arb.legendre_p_root(NG,k,weight=True) for k in range(NG)]
GX=np.array([float(a[0].mid()) for a in _r])[::-1]; GW=np.array([float(a[1].mid()) for a in _r])[::-1]
BS=(.97,.9,.8,.65,.5); LAD=((.95,1.),(.88,.95),(.81,.88),(.69,.81),(0.,.69)); H=.1; H1=.03
YV=(1.,.25,.1); EY=.5*1+1.5*.0625+2.5*.01
def atan(x): return np.array([float(arb(float(t)).atan().mid()) for t in x])
def cT(k,l):                       # M_T(1_k,1_l)=sum_j c_j L(j), k<=l ; c_0=0
    c=np.zeros(k+l+1)
    for n in range(k): c[l-n:l+n+1]+=.5; c[n+1:n+l+1]-=1
    return c
def cphi():
    c=np.zeros(6)
    for n in range(3):
        for m in range(3): c[abs(n-m)]+=.5*YV[n]*YV[m]; c[n+m+1]+=.5*YV[n]*YV[m]
        c[0]-=.5*YV[n]**2; c[1:n+1]-=YV[n]**2
    return c
CPH=cphi()
def nodes(N,W):
    br=[0,.5,.65,.8,.9,.97,1.03]
    for n in range(2,N+1): br+=[n-H,n+H]
    P=[];G=[]
    for a,b in zip(br[:-1],br[1:]):
        L=min(.25 if b<1.1 else .4,1.05*W); k=max(1,int(np.ceil((b-a)/L-1e-9))); e=np.linspace(a,b,k+1); m=(e[1:]+e[:-1])/2; r=(e[1:]-e[:-1])/2
        P.append((m[:,None]+r[:,None]*GX).ravel()); G.append((r[:,None]*GW).ravel())
    return np.concatenate(P),np.concatenate(G)
class Mesh:
    def __init__(s,N,D,W):
        s.N,s.D=N,D; p,g=s.p,s.g=nodes(N,W); s.f=1/np.sqrt(p*p+D*D); hd=[0,H1]+[H]*N
        V=lambda n:np.clip((p-n+hd[n])/(2*hd[n]),0,1); s.R0=1-V(1); R=[np.clip((p-b)/(1+H1-b),0,1)-V(2) for b in BS]
        for n in range(2,N): R.append((V(n)-V(n+1))*(p if n>=4 else 1))
        R=np.array(R); s.S=(R*(g*s.f)).sum(1); s.E=R/s.S[:,None]; s.SD=(s.R0*g*s.f).sum(); s.pD=1/s.SD; s.V=V
        s.vv=np.where(p>N-H,V(N)*(1-V(N)),0.); s.nn=p<1+H1
        # grid for the core function
        ng=1200; u=np.linspace(0,np.arcsinh((1+H1)/D),ng+1); s.wg=D*np.sinh(u); s.wg[0]=0; s.wg[-1]=1+H1; s.ng=ng
        F=lambda w:float((arb(w).log()-(arb(w)/arb(D)).asinh()).mid()); q=[F(float(t)) for t in s.wg[1:]]; s.gi=np.diff(q); s.dw=np.diff(s.wg).max()
def comp(t,W,pen):
    p,g,f,N,D,E=t.p,t.g,t.f,t.N,t.D,t.E; d=dict(W=W); W2=W*W; L=lambda v:2*W2/(W2+v*v); nn=t.nn
    a=p[:,None]-p; a*=a; a+=W2; np.divide(2*W2,a,out=a); b=p[:,None]+p; b*=b; b+=W2; np.divide(2*W2,b,out=b); Z=E*(g*f)
    if pen: a-=b; X=E*(g/p); d['Dm']=np.pi*W*((E/p*E/p)@g)-.5*((X@a)*X).sum(1); d['Dx']=[np.pi*W*((X/p)@E.T),.5*(X@a)@X.T]; a+=b
    kk=.5*a[np.ix_(nn,nn)]*b[np.ix_(nn,nn)]; a+=b; d['Pair']=(Z@a)@Z.T; del a,b
    B=2*W*atan(p/W); d['Bt']=(E*(g*B/p**2))@E.T; d['cr']=E@(g*t.R0*B/p**2); d['ext']=(t.vv*g*B)@np.ones(len(p)); d['BN']=2*W*atan([(N+H)/W])[0]
    nu=(t.R0*g*f*t.pD)[nn]; w=np.concatenate([t.wg,p[nn]]); Kn=np.empty(len(w)); HR=np.empty((len(E),len(w))); bo=np.zeros(len(w))
    for i in range(0,len(w),400):
        ww=w[i:i+400,None]; lm=ww-p; lm*=lm; lm+=W2; lm=2*W2/lm; lp=ww+p; lp*=lp; lp+=W2; lp=2*W2/lp; Kn[i:i+400]=.5*(lm[:,nn]*lp[:,nn])@nu; lm+=lp; HR[:,i:i+400]=(lm@Z.T).T
    ns=max(1,int(np.ceil(1.03/min(1.05*W,1.03)-1e-9))); e=np.linspace(0,1,ns+1); sx=((e[1:]+e[:-1])[:,None]/2+GX/(2*ns)).ravel(); sg=np.tile(GW/(2*ns),ns)
    for x,gg in zip(1+H1*GX,GW/2): bo+=gg*.5*((L(x+w[:,None]*sx)+L(x-w[:,None]*sx))@sg)
    d.update(Kn=Kn,HR=HR,bo=bo,nu=nu,kk=nu@kk@nu); d['be']=(CPH@L(np.arange(6.)))/EY; return d
def stat(t):
    g,p,E=t.g,t.p,t.E; t.Lt=(E*(g/p))@E.T; t.cL=E@(g*t.R0/p); t.m1=E@(g/p); t.m2=E@(g*p); t.cQ=E@(g*t.R0/p**2); t.Q2=((E/p)**2)@g; t.CN=(t.vv*g).sum(); t.lN=(t.vv*g*p).sum()
def idx(c,N): return [c]+list(range(5,5+N-2))
def cum(M,ix):       # cumulated matrix, index k-1: cells 1..k-1
    A=M[np.ix_(ix,ix)]; n=len(ix); R=np.zeros((n+1,n+1)); R[1:,1:]=np.cumsum(np.cumsum(A,0),1); return R
def cu1(v,ix): return np.concatenate([[0],np.cumsum(v[ix])])
def lower(t,d,cases,nm=36,wantm=False):
    N=t.N; W=d['W']; ng=t.ng; L=lambda v:2*W*W/(W*W+v*v); ks,ls=np.array([(k,l) for k in range(1,N+1) for l in range(k,N+1)]).T; out=[]; mm=[]
    T=np.array([cT(k,l)@L(np.arange(k+l+1.)) for k,l in zip(ks,ls)])
    pn=slice(ng+1,None); M2b=4/(3*W*W); M2=5.2*1.6/W+2*min(9.7/W**2,t.pD/t.D*15.6/W)
    for c in cases:
        ix=idx(c,N); Hc=np.vstack([np.zeros(d['HR'].shape[1]),np.cumsum(d['HR'][ix],0)]); a,b=ks-1,ls-1; Bt=cum(d['Bt'],ix)[a,b]; Pa=cum(d['Pair'],ix)[a,b]; cr=cu1(d['cr'],ix); cL=cu1(t.cL,ix); Lt=cum(t.Lt,ix)[a,b]
        base=.5*(Hc[a]+Hc[b])+2*d['Kn']; ps=[x*t.pD for x in LAD[c]]; res=[]; lo=-base.max(1); hi=(ps[1]*d['bo']-base).max(1)+.02
        ms=lo[:,None]+(hi-lo)[:,None]*np.linspace(0,1,nm)
        for x,q in zip(LAD[c],ps):
            Y=q*d['bo']-base; U=np.maximum(Y[:,1:ng+1],Y[:,:ng])+t.dw**2/8*(M2+q*M2b); ba=q*(Y[:,pn]@d['nu'])/t.pD
            I=np.empty(ms.shape)
            for j in range(nm): e=np.maximum(U-ms[:,j:j+1],0); I[:,j]=np.where(e[:,0]>0,np.inf,q*(e[:,1:]@t.gi) if q>0 else 0.)
            loc=ks**2/2-Lt-q*(1+cL[a]+cL[b])
            res.append((T-Bt+.5*Pa-q*(cr[a]+cr[b])-ba-d['kk']+d['be']*loc)[:,None]-ms*(1-x)-I)
        V=np.minimum(*res); out.append(V.max(1)); mm.append(ms[np.arange(len(V)),V.argmax(1)])
    return (np.array(out),ks,ls,np.array(mm)) if wantm else (np.array(out),ks,ls)
def penalty(t,d1,d2,cases):      # sup over profiles of |d^2 F_kl/d tau^2| on [W1,W2]
    N=t.N; W1,W2=d1['W'],d2['W']; L=lambda v:2*W2*W2/(W2*W2+v*v); J=lambda v:np.minimum(np.minimum(.77,4*L(v)),8*v*v/W1**2); out=[]; ks,ls=np.array([(k,l) for k in range(1,N+1) for l in range(k,N+1)]).T
    PT=np.array([np.abs(cT(k,l))@J(np.arange(k+l+1.)) for k,l in zip(ks,ls)]); p=t.p
    bu=np.where(p<=2*W1,np.minimum(.43*W2,8/3*p**3/W1**2),np.pi*W2)+.6*p/W1; bpp=np.minimum(np.minimum(4*W2,12*p),bu); BP=(t.E*(t.g*bpp/p**2))@t.E.T; BC=t.E@(t.g*t.R0*bpp/p**2)
    Kpp=min(2.54,.5*(2*2*J(2.06)+2*16*1.0609/W1**2*4*1.0609/W1**2)) if W1>4 else 2.54
    for c in cases:
        ix=idx(c,N); a,b=ks-1,ls-1; M=1+cu1(t.m1,ix); Q=1.061+cu1(t.m2,ix); pm=LAD[c][1]*t.pD; cc=cu1(BC,ix); big=np.minimum(.77*(M[a]*M[b]-1),8*(Q[a]*M[b]+M[a]*Q[b])/W1**2)+cum(BP,ix)[a,b]
        if 'Dx' in d2:
            DD=np.diag(cum(d2['Dx'][0]-d2['Dx'][1],ix)); Hs=np.concatenate([[0],np.cumsum(d2['HR'][ix],0)[:,:t.ng+1].max(1)])*1.02+.02*W2; sm=2*(DD[a]+DD[b])+2.24*(Hs[a]+Hs[b]); big=np.minimum(big,sm)
        out.append(PT+big+pm*(cc[a]+cc[b])+Kpp+6*pm*d2['bo'].max()*1.01+.0107*min(4*W2,12.4,(3*1.1/W1**2+.62/W1) if W1>1 else 99.)+(CPH[1:]@J(np.arange(1,6.)))/EY*1.5)
    return np.array(out)
QA=3e-5      # quadrature and rounding, in units sc (paper, section on errors)
def main():
    from tail import epsB
    D=float(sys.argv[1]); N=int(sys.argv[2]); W,We=float(sys.argv[3]),float(sys.argv[4]); t0=time.time(); rows=[]; prev=None; h=.01; wmin=9.; n=0; ks=None
    while True:
        t=Mesh(N,D,W); stat(t); assert (np.cumsum(t.E[[0]+list(range(5,len(t.E)))],0)*t.f).max()<1.6 and (np.cumsum(t.E[[4]+list(range(5,len(t.E)))],0)*t.f).max()<1.6
        d=comp(t,W,W<2.2); F,ks,ls=lower(t,d,range(5)); n+=1; cn=1.001
        if not prev:       # w-part (loc): smallest entry after the tail, and the size used in the penalty
            lm=9.; lx=0.
            for c in range(5):
                ix=idx(c,N); a,b=ks-1,ls-1; Lt=cum(t.Lt,ix)[a,b]; cL=cu1(t.cL,ix); fD=cum((t.E*(t.g*t.f))@t.E.T,ix)[a,b]; lx=max(lx,(ks**2/2-fD).max())
                for x in LAD[c]: lo=ks**2/2-Lt-x*t.pD*(1+cL[a]+cL[b]); lo[(ks==N)&(ls==N)]-=H/3*(N+.01)*cn; lm=min(lm,lo.min())
            m=np.arange(N,20000.); lm-=((m+.5)*D*D/((m-H)**2*(m+1)**2)).sum()+1e-8; print('p_D %.5f; smallest w-part after the tail %.5f (must be > 0), largest w-part %.3f (must be <= 1.5)'%(t.pD,lm,lx)); good=lm>0 and lx<=1.5
        if prev:
            tp,dp,Fp=prev; P=penalty(t,dp,d,range(5)); dt=np.log(W/dp['W']); s1=2*dp['W']**2/(1+dp['W']**2); s2=2*W*W/(1+W*W); pen=P*dt*dt/8
            low=(np.minimum(F,Fp)-pen)/s2-QA*s2/s1; nn=(ks==N)&(ls==N)
            exB=H/3*d['BN']*cn/s1; exL=d['be']/s1*H/3*(N+.01)*cn; ex=exB+exL; e=epsB(dp['W'],W,N,D)
            o1=low.min(1)-ex*2/(N*(N+1)); l2=low.copy(); l2[:,nn]-=ex; o2=l2.min(1); fin=np.maximum(o1,o2)-e; j=low.argmin(1)
            rows.append([dp['W'],W]+[float(x) for x in fin]+[float(e),float(pen.max()/s2)]+[float(low[c,j[c]]) for c in range(5)]+[int(ks[x]*100+ls[x]) for x in j])
            goal=max(.1*low.min(),.0015); h=min(.25,dt*1.3,np.sqrt(8*goal*s2/max(P.max(),1e-9)))
        if W>=We: break
        t2=t; prev=(t,d,F); W=min(We,W*np.exp(h)); assert resource.getrusage(resource.RUSAGE_SELF).ru_maxrss<280e6
    R=np.array(rows); print('W %g..%g steps %d'%(float(sys.argv[3]),We,n),'FINAL lower bound per profile class (after tail):',' '.join('%.4f'%x for x in R[:,2:7].min(0)),'| max eps %.4f max pen %.4f'%(R[:,7].max(),R[:,8].max()),'s %.0f MB %.0f'%(time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
    for lo,hi in ((.1,.3),(.3,1),(1,3),(3,10),(10,40),(40,200),(200,1e5)):
        m=(R[:,0]>=lo*.999)&(R[:,0]<hi)
        if m.any(): q=R[m]; print('  W %g-%g: steps %d explicit '%(lo,hi,m.sum())+' '.join('%.4f'%x for x in q[:,9:14].min(0))+' | eps %.4f pen %.4f | final '%(q[:,7].max(),q[:,8].max())+' '.join('%.4f'%x for x in q[:,2:7].min(0)))
    print('LARGE W: smallest FINAL %.4f: %s'%(R[:,2:7].min(),'PASS' if good and R[:,2:7].min()>0 else 'REFUSED')); json.dump(rows,open(sys.argv[5],'w'))
if __name__=='__main__': main()
