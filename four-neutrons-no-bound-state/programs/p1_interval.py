# Program 1, three-body part: certificate of inequality (I):  -X_q <= (w/4) S  for all q in [q1,q2]
# usage: p1_interval.py q1 q2 [key=value]   ;  last line RESULT q1 q2 total OK|FAIL
# chain: fine Gauss nodes (nf per cell; error e1, separate bound) -> orthogonal projection on polynomials of degree <np per cell (residual computed, Parseval over all j)
#        -> blocks j<=JM (parity +-), eigenvectors kept for j<=J2, tail blocks j>J2 bounded one by one, j>JM by Parseval -> Gram matrices with box-wise upper bounds of (wS/4)^-1 -> largest eigenvalue
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from p1_weight import *
RND=2e-6 # rounding of the kernel per partial wave (rounding lemma, t_rounding.py)
DEF=dict(nf=12,np=4,r3=4.,r2=9.,jb=99,J2=13,JM=21,rmax=24.,cw=.5,nsub=16,tol=.004,ntol=.05,xf=5,ng=18,h=1.2,ctl=1.,sign=1,r0=0.,half=0,gbmax=3.5) # sign=-1, ctl: controls; half=1,2: only one end of the interval (test)
def gcells(): return np.array([0,.5,1.0,1.5,2.0,2.45,2.8,3.0,3.1,pi])
def main(q1,q2,o):
    t0=time.time(); sy=Sys(); 
    if o['ctl']!=1:
        for c in sy.ch: c['c']=c['c']*sqrt(o['ctl'])
    ev=Env(sy,o['cw']); ed=cells((q1+q2)/2,o['rmax'],h=o['h'],r0=o['r0']); nc=len(ed)-1; X=xboxes(o['xf']); nsub=o['nsub']; p=sy.pos; np_=len(p); nf,nq=o['nf'],o['np']
    R,W,C=rcells(ed,nf); N=len(R); QP=[] # orthonormal polynomials (weight r^2) on every cell at the nodes
    subs=[(i,ed[i]+(ed[i+1]-ed[i])*k/nsub,ed[i]+(ed[i+1]-ed[i])*(k+1)/nsub) for i in range(nc) for k in range(nsub)]; tmp=[ev.inv(a,b,X[:-1],X[1:],q1,q2) for i,a,b in subs]; IM=np.array([z[0] for z in tmp]); IU=np.array([z[1] for z in tmp])
    ub=np.array([IU[[k for k,s in enumerate(subs) if s[0]==i]].max((0,2)) for i in range(nc)]); rf=[] # QR gives polynomials; keep triangular factor for evaluation elsewhere
    for i in range(nc):
        r=R[C==i]; w=np.sqrt(W[C==i]); y=(2*r-ed[i]-ed[i+1])/(ed[i+1]-ed[i]); V=np.array([y**k for k in range(nq)]).T; q,rr=np.linalg.qr(V*w[:,None]); QP.append(q); rf.append(np.linalg.inv(rr))
    ge=gcells(); xg,wg=leggauss(o['ng']); G=np.concatenate([a+(b-a)*(xg+1)/2 for a,b in zip(ge[:-1],ge[1:])]); WG=np.concatenate([wg*(b-a)/2 for a,b in zip(ge[:-1],ge[1:])])*np.sin(G)
    alljs=list(range(1,o['JM']+1,2)); deg=[min(nq,4 if ed[i]<o['r3'] else 3 if ed[i]<o['r2'] else 2) for i in range(nc)]; keep=np.array([k<deg[i] for i in range(nc) for k in range(nq)]); st=np.cumsum([0]+deg); js=alljs; M=int(keep.sum()); act={j:np.where(np.abs(sy.m2[p])<=j)[0] for j in js}; out=[]
    swA=np.array([np.sqrt(ub[C,c]*W) for c in sy.c]) # [comp,node] sqrt(u W)
    EE=(2*q1*q1/3,2*q2*q2/3) if q2>q1 else (2*q1*q1/3,)
    for E in (EE if o['half']==0 else EE[o['half']-1:o['half']]):
        kept=[]; drop=0.; tj={}; par=0.; asym=0.
        for bt in range(0,len(alljs),o['jb']):
            js=alljs[bt:bt+o['jb']]; tf=np.zeros((nc,nc)); tp=np.zeros((nc,nc))
            acc={(j,e):np.zeros((len(act[j]),len(act[j]),M,M)) for j in js for e in (1,-1)};
            for g in range(len(G)):
                x=np.cos(G[g]); Rt=sy.rot(G[g]); dv={}
                for j in js:
                    d=dmat(j,G[g]); pa=p[act[j]]; I=(j-sy.m2[pa])//2; dv[j]=(d[np.ix_(I,I)]*2*pi*WG[g],d[np.ix_(I,(j+sy.m2[pa])//2)]*sy.eta[pa][None,:]*2*pi*WG[g])
                sn=sqrt(max(0,1-x*x)); 
                for i in range(nc):
                    a=np.repeat(R[C==i],N); b=np.tile(R,nf); T=a*a+b*b+a*b*x+E; P1=Phi(sy.ch,-b*sn,-(b*x+a/2)); P2=Phi(sy.ch,-b*sn/2,-(a+b*x/2))/T
                    K=np.zeros((np_,sy.ns,nf*N)); P2=P2*o['sign']
                    for q_,A in enumerate(p):
                        for s1 in (0,1): K[q_]-=P1[sy.ip[A],s1][sy.sp]*P2[sy.ip][:,s1,sy.sp[A]]
                    K=np.einsum('abn,bc->acn',K,Rt,optimize=True).reshape(np_,sy.ns,nf,N)*swA[p][:,None,C==i,None]*swA[None,:,None,:]
                    K2=(K**2).sum((0,1,2)); K=np.tensordot(K,QP[i],([2],[0])) # [A,B,N,nq]
                    Z=np.stack([K[:,:,C==k]for k in range(nc)],2); Z=np.einsum('abknm,knr->abmkr',Z,np.array(QP),optimize=True) # [A,B,mu(i),k,nu]
                    f=2*8*pi**2*WG[g]; tf[i]+=f*np.array([K2[C==k].sum() for k in range(nc)]); Z=Z.reshape(np_,sy.ns,nq,nc*nq)[:,:,:deg[i]][:,:,:,keep]; zz=(Z**2).sum((0,1,2)); tp[i]+=f*np.array([zz[st[k]:st[k+1]].sum() for k in range(nc)])
                    for j in js:
                        aj=act[j]; pa=p[aj]; Y=Z[aj]; X1=Y[:,pa]*dv[j][0][:,:,None,None]; X2=Y[:,sy.pa[pa]]*dv[j][1][:,:,None,None]; acc[j,1][:,:,st[i]:st[i+1]]+=X1+X2; acc[j,-1][:,:,st[i]:st[i+1]]+=X1-X2
            for (j,e) in list(acc):
                A=acc.pop((j,e)); na=A.shape[0]; A=A.transpose(0,2,1,3).reshape(na*M,na*M); asym=max(asym,abs(A-A.T).max()); A=(A+A.T)/2; par+=(j+1)*(A**2).sum()
                if j<=o['J2']:
                    w,U=np.linalg.eigh(A); k=np.where((w>o['tol'])|(w<-o['ntol']))[0]; drop=max(drop,lam_top(A-(U[:,k]*w[k])@U[:,k].T,8*UR*(len(k)+3)**2*abs(w).max())); full=np.zeros((np_,M,len(k))); full[act[j]]=U[:,k].reshape(na,M,len(k)); fz=np.zeros((np_,nc*nq,len(k))); fz[:,keep]=full; full=fz; kept+=[(j,e,w[z],full[:,:,y]) for y,z in enumerate(k)]
                else: tj[j]=max(tj.get(j,0),lam_top(A))
        res=np.maximum(tf-tp,0); eP=sqrt(res.sum()+1e-11*tf.sum()); gb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e9 if sys.platform=='darwin' else 1e6)
        if gb>o['gbmax']: sys.exit('memory limit %.2f GB'%gb)
        eJ=sqrt((max(tp.sum()-par,0)+(4*sqrt(tf.sum())*RND+1e-11*tf.sum()))/(o['JM']+3)); K=len(kept); jk=np.array([z[0] for z in kept]); ek=np.array([z[1] for z in kept]); sg=np.array([z[2] for z in kept]); F=np.array([z[3] for z in kept]).reshape(K,np_,nc,nq)
        for a_,A in enumerate(p): F[:,a_]/=np.sqrt(ub[:,sy.c[A]])[None,:,None] # coefficients w.r.t. orthonormal polynomials, unweighted
        y,v=leggauss(nq+1); yy,vv=leggauss(o['J2']+1); jl_=list(range(1,o['J2']+1,2)); xb=(X[:-1,None]+X[1:,None])/2+(X[1:,None]-X[:-1,None])/2*yy[None,:]; wb=(X[1:,None]-X[:-1,None])/2*vv[None,:]; dd={j:np.array([[dmat(j,np.arccos(z)) for z in row] for row in xb]) for j in jl_}
        lag=[]
        for (i,a,b) in subs: rr=a+(b-a)*(y+1)/2; yl=(2*rr-ed[i]-ed[i+1])/(ed[i+1]-ed[i]); L=(np.array([yl**k for k in range(nq)]).T@rf[i]).T; lag.append((i,L*(rr*np.sqrt(v*(b-a)/2))[None,:]))
        lam={}
        for mu in jl_:
            Gm=np.zeros((K,K)); idx=np.where(jk>=mu)[0]
            for a_,A in enumerate(p):
                c=sy.c[A]
                for sgn in (1,-1):
                    m2=sgn*sy.m2[A]; good=np.array([k for k in idx if jk[k]>=abs(m2)])
                    if len(good)==0: continue
                    dm={j:dd[j][:,:,(j-mu)//2,(j-m2)//2]*sqrt((j+1)/2) for j in jl_ if j>=max(mu,abs(m2))}; jl=list(dm); PB=np.array([[(dm[j]*dm[jj]*wb).sum(1) for jj in jl] for j in jl]); ph=np.ones(len(good)) if sgn==1 else ek[good]*sy.eta[A]; ps_=np.array([jl.index(z) for z in jk[good]])
                    for a2,A2 in enumerate(p):
                        if (sy.st[A][1:]!=sy.st[A2][1:]) or sy.ch[sy.c[A2]]['name']!=sy.ch[c]['name']: continue
                        BB=np.einsum('sx,abx->sab',IM[:,c,sy.c[A2]],PB,optimize=True); Gs=np.zeros((len(good),)*2)
                        for s_,(i,L) in enumerate(lag): Gs+=((F[good,a_,i]@L)@(F[good,a2,i]@L).T)*BB[s_][ps_][:,ps_]
                        Gm[np.ix_(good,good)]+=Gs*np.outer(ph,ph)/2
            Gm=Gm[np.ix_(idx,idx)]; Gm=(Gm+Gm.T)/2; dl=1e-6*max(1.,np.diag(Gm).max()); L_=np.linalg.cholesky(Gm+dl*np.eye(len(idx))); Bm=L_.T@(sg[idx][:,None]*L_); lam[mu]=lam_top((Bm+Bm.T)/2,1e-12*np.trace(Gm)) # L L^T>=G: a larger Gram matrix can only raise the value
        tm=max(list(tj.values())+[0]); tot=max(lam.values())+max(drop,tm,eJ)+eP; out.append(tot)
        worst=sorted([(float('%.1e'%res[i,k]),i,k) for i in range(nc) for k in range(nc)],reverse=True)[:4]
        print('E %.5f cells %d M %d kept %d asym %.0e'%(E,nc,M,K,asym),'lambda',{k:round(float(v),4) for k,v in lam.items()},'dropped %.4f'%drop,'tail blocks',{k:round(float(v),4) for k,v in tj.items()},'j>JM %.4f'%eJ,'projection %.4f'%eP,worst,'HS %.3f'%sqrt(tf.sum()),'SUM %.4f'%tot,'t %.0f GB %.2f'%(time.time()-t0,gb),flush=True)
    return max(out),ed,ub
if __name__=="__main__":
    o=dict(DEF)
    for a in sys.argv[3:]: k,v=a.split('='); o[k]=type(DEF[k])(float(v))
    from p1_errors import report, Real
    q1,q2=float(sys.argv[1]),float(sys.argv[2]); t,ed,ub=main(q1,q2,o); sy=Sys(); ev=Env(sy,o['cw']); X=xboxes(o['xf']); ubo=ev.beyond(o['rmax'],X,q1,q2); chk,wh=ev.raw_check(q1,q2,o['rmax']); print('raw check of the weight bound: largest (raw/bound-1) %.2e at'%chk,wh)
    er=report(sy,Real(sy),q1,q2,ed,ub,ubo,o['nf'],gcells(),o['ng'],o['JM'],ev); add=er['inner']+er['nodes']+er['outer']+er['E']+er['angle']+sqrt(er['parseval'])+1e-5; print('errors',{k:'%.2e'%v for k,v in er.items()},'finite part %.4f'%t); t+=add; print('RESULT %s %s %.4f %s'%(sys.argv[1],sys.argv[2],t+5e-5,'OK' if t+5e-5<1 and chk<1e-9 and o['half']==0 else 'PART' if o['half'] else 'FAIL'),'(1e-5 for rounding included)')
