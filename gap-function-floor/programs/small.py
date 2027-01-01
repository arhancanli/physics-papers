# Phonon frequencies 0 < W <= W0 (W0 <= 0.1), units 2W^2: lower bounds of F_kl, valid for all W in (Wl,W0], all p in [x0,x1]*p_D and all
# profiles 0<=Delta<=D. G(v)=1/(W^2+v^2). Integrands are rational times 1/sqrt(w^2+D^2) on every pair of pieces; difference quotients inside a piece.
import sys,json,time,resource,numpy as np
from big import GX,GW,NG,BS,LAD,H,H1,YV,EY,cT,CPH
ETA=2e-4; RHOG=(64/15)/(1-1/9)*3.**(-2*(NG-1))       # Gauss error factor for the ellipse rho=3 (times M times half length)
def graded(a,b,mx):
    h=(b-a)/2; pts=[0.]; s=ETA
    while s<h*.7: pts.append(s); s*=3
    pts.append(h); o=[]
    for x,y in zip(pts[:-1],pts[1:]):
        k=max(1,int(np.ceil((y-x)/mx-1e-9))); o+=list(x+(y-x)*np.arange(k)/k)
    o=np.array(o+[h]); return np.concatenate([a+o,(b-o[::-1])[1:]])
class Piece: pass
class M:
    def __init__(s,N,D,c,Wl=0.):
        s.N,s.D=N,D; s.Wl=Wl; cap=1.05*Wl if Wl>=.02 else 9.; b=s.b=BS[c]; a=s.a=.6*b; hd=s.hd=[0,H1]+[H]*N; br=[a,b]+([1-H1] if b<1-H1-1e-9 else [])+[1+H1]
        for n in range(2,N+1): br+=[n-H,n+H]
        s.P=[]
        from flint import arb
        ash=lambda x:float((arb(x)/arb(D)).asinh().mid()); F0=lambda x:ash(x); F1=lambda x:float((arb(x)**2+arb(D)**2).sqrt().mid())      # int f_D, int w f_D
        def lin(u0,u1,al,be): return al*(F0(u1)-F0(u0))+be*(F1(u1)-F1(u0))     # int (al+be w) f_D
        R=[(0.,1-H1,1.,0.),(1-H1,1+H1,(1+H1)/(2*H1),-1/(2*H1))]; s.pD=1/sum(lin(*r) for r in R)
        s.sl=sum(lin(max(r[0],a),*r[1:]) for r in R); 
        ln=lambda x,y:float((arb(y)/arb(x)).log().mid()); s.sh=ln(a,1-H1)+(1+H1)/(2*H1)*ln(1-H1,1+H1)-1.
        def W2(u0,u1,al,be):       # int w (al+be w) f_D ; int w^2 f_D = (w r - D^2 asinh)/2
            q=lambda x:(x*F1(x)-D*D*F0(x))/2; return al*(F1(u1)-F1(u0))+be*(q(u1)-q(u0))
        t=1+H1-b; cells=[[(b,1+H1,-b/t,1/t),(1+H1,2-H,1.,0.),(2-H,2+H,(2+H)/(2*H),-1/(2*H))]]+[[(n-H,n+H,-(n-H)/(2*H),1/(2*H)),(n+H,n+1-H,1.,0.),(n+1-H,n+1+H,(n+1+H)/(2*H),-1/(2*H))] for n in range(2,N)]
        s.S=[sum((lin if n<4 else W2)(*r) for r in cells[n-1]) for n in range(1,N)]
        for lo,hi in zip(br[:-1],br[1:]):
            q=Piece(); e=q.e=graded(lo,hi,min(cap,.15 if hi-lo>.25 else .1)); m=(e[1:]+e[:-1])/2; r=q.r=(e[1:]-e[:-1])/2; w=q.w=(m[:,None]+r[:,None]*GX).ravel(); q.g=(r[:,None]*GW).ravel(); q.f=1/np.sqrt(w*w+D*D); q.cD=w*q.f
            A=np.zeros((N,3)); mid=(lo+hi)/2        # e_n=al/w+be+ga*w
            for u0,u1,al,be in R:
                if u0<mid<u1: A[0]=(al,be,0)
            for n in range(1,N):
                for u0,u1,al,be in cells[n-1]:
                    if u0<mid<u1: A[n]=((al,be,0) if n<4 else (0,al,be)); A[n]/=s.S[n-1]
            q.A=A; q.E=A[:,:1]/w+A[:,1:2]+A[:,2:]*w; q.core=hi<=b+1e-12; q.band=next(l for l in range(1,N+1) if hi<=l+hd[l]+1e-9); q.lip=np.abs(A[:,0]).sum()/lo**2+np.abs(A[:,2]).sum(); s.P.append(q)
    def gram(s,W0s):
        # band matrices: A: 1/v^2, B: cD cD'/v^2, C[W0]: cD cD' W0^2/(d^2+W0^2)/v^2 (d=distance of the segments), S[W0]: cD cD' G_W0(w+y) e+ e+' ; all times 1/4, sum over both orders
        N=s.N; Kl=s.Wl if s.Wl>=.02 else 0.; z=lambda:np.zeros((N+1,N,N)); A,B=z(),z(); C=[z() for _ in W0s]; S=[z() for _ in W0s]; err=0.; cor=0.; s.ro=0.
        for j,Q in enumerate(s.P):
            for i,P in enumerate(s.P[:j+1]):
                if P.core and Q.core: continue
                w=P.w[:,None]; y=Q.w; gg=(P.g[:,None]*Q.g*(.25 if i==j else .5)); cc=P.cD[:,None]*Q.cD; l=Q.band; li,hi,lj,hj=P.e[:-1],P.e[1:],Q.e[:-1],Q.e[1:]
                dist=np.maximum(np.maximum(lj-hi[:,None],li[:,None]-hj),0.); nz=np.flatnonzero((np.abs(P.A).sum(1)+np.abs(Q.A).sum(1))>0)
                if i==j:
                    DD=np.array([(Q.A[n,2]-Q.A[n,0]/(w*y)) for n in nz]); mask=1.; kv=((w-y)**2/((w-y)**2+Kl*Kl) if Kl else 1.); err+=RHOG*2*2.25*2*(1.6*Q.lip)**2*(Q.r.sum()*2)**2
                else:
                    v=w-y; kv=v*v/(v*v+Kl*Kl) if Kl else 1.; DD=np.array([(P.E[n][:,None]-Q.E[n])/v for n in nz]); bad=dist<=1e-13; assert bad.sum()==(1 if i==j-1 else 0),(i,j,bad.sum())
                    mask=np.where(np.repeat(np.repeat(bad,NG,0),NG,1),0.,1.); dd=np.where(bad,1,dist); mi=np.minimum(dd-.667*P.r[:,None],dd-.667*Q.r); assert mi[~bad].min()>0
                    err+=(RHOG*2*2*144*.5*4*np.outer(P.r,Q.r)/mi**2)[~bad].sum(); cor+=.5*bad.sum()*ETA**2*max(P.lip,Q.lip)**2; s.ro+=(.5*4*np.outer(P.r,Q.r)*64/dd**2)[~bad].sum()
                DD=DD.reshape(len(nz),-1); x=np.ix_(nz,nz); wt=(gg*mask*kv*np.ones_like(gg)).ravel(); A[l][x]+=(DD*wt)@DD.T; wt*=cc.ravel(); B[l][x]+=(DD*wt)@DD.T
                sg=np.array([P.E[n][:,None]+Q.E[n] for n in nz]).reshape(len(nz),-1); d2=np.repeat(np.repeat(dist,NG,0),NG,1).ravel()**2; w2=(gg*cc).ravel(); sp=((w+y)**2).ravel()
                for q,W0 in enumerate(W0s):
                    C[q][l][x]+=(DD*(wt*((W0*W0-Kl*Kl)/(d2+W0*W0))))@DD.T; S[q][l][x]+=(sg*(w2/(sp+W0*W0)))@sg.T
        cs=lambda X:np.cumsum(X,0); return cs(A),cs(B),[cs(c) for c in C],[cs(c) for c in S],err,cor
def I_low(R): at=np.arctan; return .5*at(R)**2+at(R/2)*(at(1.5*R)-at(R))
def kapint(s,Wl,W0):      # inf over W in [Wl,W0] of int_[0,b]^2 f_D f_D' W^2 G(w-y) G(w+y) >= (Wl/W0)^2 * (value at W0); Gauss, segments <= 1.05 W0
    n=int(np.ceil(s.b/min(.15,1.05*W0))); e=np.linspace(0,s.b,n+1); m=(e[1:]+e[:-1])/2; r=s.b/(2*n); w=(m[:,None]+r*GX).ravel(); g=np.tile(r*GW,n)/np.sqrt(w*w+s.D**2)
    return (Wl/W0)**2*(g@(W0*W0/((W0*W0+(w[:,None]-w)**2)*(W0*W0+(w[:,None]+w)**2)))@g)-1e-7
def bounds(s,cells,x0,x1,np_=24,K=True):
    N,D,a,b,pD=s.N,s.D,s.a,s.b,s.pD; W0s=[c[1] for c in cells]; A,B,C,S,err,cor=s.gram(W0s); out=[]
    w=np.concatenate([q.w for q in s.P]); g=np.concatenate([q.g for q in s.P]); f=np.concatenate([q.f for q in s.P]); E=np.concatenate([q.E for q in s.P],1); o=w>b; rem=np.log(b*b/(b*b-a*a))/(2*b*b); jj=np.arange(1,6.)
    L1=(E*(g*w))@E.T; L1[0]=0; L1[:,0]=0; c0=(E*(g*w))@E[0]; T3=(E[:,o]*(g*w*(1/(w*w-a*a)-1/w**2))[o])@E[:,o].T
    pp=np.linspace(x0,x1,np_+1)*pD
    for q,(Wl,W0) in enumerate(cells):
        G=lambda v:1/(W0*W0+v*v); be=(CPH[1:]@G(jj))/EY; h0=E[:,o]@(g*w*f*G(w))[o]; kap=max(1/(D*D+z*z)*I_low(z/W0) for z in (.01,.02,.03,.05,.08,.12,.17)) if K else 0.; kap=max(kap,kapint(s,Wl,W0)) if K and W0>=.009 else kap; r={}
        for l in range(1,N+1):
            Ml=l+s.hd[l]; u=w<Ml; far=1/(Ml-w[u])-1/(Ml+w[u])+W0*W0/(3*(Ml+w[u])**3); Fa=.5*(E[:,u]*(g[u]*far))@E[:,u].T
            for k in range(1,l+1):
                def quad(X,i,j):       # p-polynomial of the form with vectors (p,1_{n<i}), (p,1_{n<j})
                    return np.array([X[1:i,1:j].sum(),X[0,1:i].sum()+X[0,1:j].sum(),X[0,0]])
                cc=cT(k,l)[1:]; j=np.arange(1,len(cc)+1.); MT=(cc*np.where(cc>0,G(j),1/(j**2+Wl**2))).sum(); qA=[quad(A[l]-B[l],k,k),quad(A[l]-B[l],l,l)]; qC=[quad(C[q][l],k,k),quad(C[q][l],l,l),quad(C[q][l],k,l)]
                com=quad(B[l],k,l)-quad(S[q][l],k,l)+quad(Fa,k,l)+quad(T3,k,l); com[2]+=rem; PP=[]
                lo=np.array([k*k/2-L1[1:k,1:l].sum(),-1-c0[1:k].sum()-c0[1:l].sum(),0.]); c1=np.array([-h0[1:k].sum()-h0[1:l].sum(),1/b**2-2*h0[0]]); best=9.; wx=0
                for th in ((1.,) if k==l else (.5,1.,1.5,2.,3.,5.,9.)):       # ab <= (th a^2 + b^2/th)/2
                    Dk=com+.5*(th*(qA[0]+qC[0])+(qA[1]+qC[1])/th)-qC[2]; ba=be*lo-Dk; ba[0]+=MT-(3*err+1.5*cor)*(th+1/th)
                    PP.append([ba-np.array([c1[0],c1[1]-t*c1[0],-t*c1[1]]) for t in (s.sl,s.sh)])
                for p1,p2 in zip(pp[:-1],pp[1:]):
                    gain=p1*p1*kap
                    if K and Wl>0:
                        for z in (Wl,W0,.5*(Wl+W0),2*W0):
                            th=1-p2*(s.sh+np.log(a/z)) if z<a else 0
                            if th>0: gain=max(gain,th*th*min(x*x/((x*x+z*z)*(x*x+4*z*z)) for x in (Wl,W0)))
                    v=max(min(min(Q@[1,p1,p1*p1],Q@[1,p2,p2*p2])-max(Q[2],0)*(p2-p1)**2/4 for Q in P) for P in PP)+gain
                    if v<best: best=v; wx=p1/pD
                r[k,l]=(best,wx)
        out.append(r)
    return out,err,cor
_g=[float('%.4f'%z) for z in np.geomspace(.02,.1,19)]
CE=[[(0,.006),(.006,.01),(.01,.014),(.014,.02)]]+[[(a,b)] for a,b in zip(_g[:-1],_g[1:])]; CE4=[[(0,1e-5),(1e-5,5e-4),(5e-4,3e-3)]+CE[0][1:]]+CE[1:]; CE4[0].insert(3,(.003,.006))
if __name__=='__main__':
    from tail import epsS
    D=float(sys.argv[1]); N=int(sys.argv[2]); t0=time.time(); js=[]; eps=sum(epsS(N,D)); exL=1.2992*H/3*(N+.01)*1.001; tot=9.
    for c in [int(x) for x in sys.argv[3]]:
        for ce in (CE4 if c==4 else CE):
            m=M(N,D,c,ce[0][0]); o,err,cor=bounds(m,ce,*LAD[c],np_=60 if c==4 else 24)
            for q,r in zip(ce,o):
                k=min(r,key=lambda z:r[z][0]); k2=min((z for z in r if z!=(N,N)),key=lambda z:r[z][0]); fin=max(r[k][0]-exL*2/(N*(N+1)),min(r[k2][0],r[N,N][0]-exL))-eps-1e-6; tot=min(tot,fin)
                print('b %.2f W (%g,%g] explicit %.4f at'%(m.b,*q,r[k][0]),k,'p/pD %.3f'%r[k][1],'NN %.3f'%r[N,N][0],'FINAL %.4f'%fin,'quad %.0e corner %.0e sumabs %.0e n %d s %.0f MB %.0f'%(err,cor,m.ro,sum(len(z.w) for z in m.P),time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True); js.append([c,q,float(fin),[[i[0],i[1],float(v[0])] for i,v in r.items()]])
    print('SMALL W: smallest FINAL %.4f: %s'%(tot,'PASS' if tot>0 else 'REFUSED')); json.dump(js,open(sys.argv[4],'w'))
