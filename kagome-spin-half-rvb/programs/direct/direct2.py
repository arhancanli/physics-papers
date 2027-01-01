"""Small cells (T_0 at 20 legs: 7 + 4 legs) as ONE matrix, no Lemma 1. PROGRAM ONE: exact forms T (e_0 cut, weight r) and T + E = 2 r x (e_0 open) = sum over the 6^g bond words of (form of U) x (form of L)
in double precision (nets of rvb.py, contraction of verify1.py), one block for every total S_z >= 0. Proves lo T <= T + E <= hi T by Cholesky with a shift for all roundings.
usage: direct2.py PAT:NAME [LO HI] ; env R, FIND=1 (true interval by Lanczos), CONTROL=1"""
import sys,os; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE); import gate; from mx import *
import scipy.linalg as sl; from verify1 import net64,tensor,words,TRW
u=2.**-53
class Mat:
    def __init__(s,V,cut,bonds,r,lower):
        s.H=H=Half(V,cut,bonds,r); H.net64=net64(H,V,set(cut),list(bonds),r); n=s.n=H.n; W=words(len(bonds)); lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n)).T; sz=(lab==1).sum(1)-(lab==2).sum(1); s.sec={int(m):np.nonzero(sz==m)[0] for m in np.unique(sz)}
        t=[tensor(H,[op1(c,r) for c in (w.translate(TRW) if lower else w)],False) for w in W]; ab=[tensor(H,[op1(c,r) for c in (w.translate(TRW) if lower else w)],True) for w in W]; s.S={}; s.row=np.zeros((len(W),3**n)); s.K=len(H.V)*(36*6+8)+40
        for m,a in s.sec.items():
            for mp,b in s.sec.items():
                ix=np.zeros((len(a),len(b)),np.int64); bad=np.zeros(ix.shape,bool)
                for q in range(n): c=CODE[lab[a,q]][:,lab[b,q]]; bad|=c<0; ix=ix*6+np.maximum(c,0)
                ix[bad]=6**n; ws=[]; xs=[]
                for i in range(len(W)):
                    v=ab[i][ix]; s.row[i,a]+=v.sum(1)
                    if v.any(): ws.append(i); xs.append(t[i][ix])
                if ws: s.S[m,mp]=(np.array(ws),np.stack(xs))
if __name__=='__main__':
    pat,name=sys.argv[1].split(':'); r=float(os.environ.get('R','1.046875')); U,L,cut,bonds=win(PAT[pat],name); g=len(bonds); W=words(g); A,B=Mat(U,cut,bonds,r,False),Mat(L,cut,bonds,r,True); n=A.n+B.n; lg('cell',sys.argv[1],'legs',A.n,B.n,'bonds',g,'t %.0f rss %d'%(time.time()-T0,rs()))
    co=lambda w:float(np.prod([{'N':1.,'Z':-1.}.get(x,2*r) for x in w])); cT=np.array([co(w) if w[0]=='N' else 0. for w in W]); cR=np.array([co(w) for w in W])       # T and T + E
    eT,eR=((np.abs(c)[:,None]*1.).T for c in (cT,cR)); row=lambda c:np.einsum('w,wa,wb->ab',np.abs(c),A.row,B.row,optimize=True); aT,aR=row(cT),row(cR); kap=1.1*(A.K+B.K+len(W)+20)*u; Ms=range(0,n+1)
    def comb(M,a,b):
        """a T + b (T + E) on total S_z = M; rows (m, i, k)"""
        ms=[m for m in A.sec if M-m in B.sec]; d={m:len(A.sec[m])*len(B.sec[M-m]) for m in ms}; o={}; z=0
        for m in ms: o[m]=z; z+=d[m]
        X=np.zeros((z,z)); c=a*cT+b*cR
        for m in ms:
            for mp in ms:
                if mp<m or (m,mp) not in A.S or (M-m,M-mp) not in B.S: continue
                wa,x=A.S[m,mp]; wb,y=B.S[M-m,M-mp]; cm,ia,ib=np.intersect1d(wa,wb,return_indices=True)
                if not len(cm): continue
                k=len(cm); n1,n2=x.shape[1:]; k1,k2=y.shape[1:]; z_=((c[cm][:,None]*x[ia].reshape(k,-1)).T@y[ib].reshape(k,-1)).reshape(n1,n2,k1,k2).transpose(0,2,1,3).reshape(n1*k1,n2*k2); X[o[m]:o[m]+d[m],o[mp]:o[mp]+d[mp]]=z_
                if mp!=m: X[o[mp]:o[mp]+d[mp],o[m]:o[m]+d[m]]=z_.T
        for m in ms: q=slice(o[m],o[m]+d[m]); X[q,q]=(X[q,q]+X[q,q].T)/2
        rw=max(float((abs(a)*aT+abs(b)*aR)[np.ix_(A.sec[m],B.sec[M-m])].max()) for m in ms); return X,rw
    def proved(lo,hi,verbose=True):
        ok=True; sm=0.
        for M in Ms:
            for nm,a,b in (('hi',1+hi,-1.),('lo',-(1+lo),1.)):
                X,rw=comb(M,a,b); N=len(X); sh=1.01*kap*rw+4*(N+3)*u*1.1*float(np.abs(np.diag(X)).sum()); dm=float(np.diag(X).min()); X[np.arange(N),np.arange(N)]-=sh; x,info=sl.lapack.dpotrf(X.T,lower=1,overwrite_a=1,clean=0); good=info==0 and bool(np.all(np.isfinite(np.diag(x)))) and dm>0; ok&=good; sm=max(sm,sh/dm); del X,x
                if verbose: lg('   S_z',M,'size',N,nm,'positive' if good else 'NOT positive','shift %.2e smallest diagonal %.2e'%(sh,dm),'t %.0f rss %d'%(time.time()-T0,rs()))
                if not good and not verbose: return False,sm
        return ok,sm
    if os.environ.get('FIND')=='1':
        import scipy.sparse.linalg as sla
        ends=[]
        for M in (0,1,2):
            X,_=comb(M,1.,0.); Lc=np.tril(sl.lapack.dpotrf(X.T,lower=1,overwrite_a=1)[0]); C,_=comb(M,0.,1.); op=sla.LinearOperator(C.shape,matvec=lambda x:sl.solve_triangular(Lc,C@sl.solve_triangular(Lc,x,lower=True,trans='T'),lower=True),dtype=float); a=sla.eigsh(op,1,which='SA',tol=1e-6,ncv=30)[0][0]-1; b=sla.eigsh(op,1,which='LA',tol=1e-6,ncv=30)[0][0]-1; ends.append((a,b)); lg('   true interval, S_z =',M,'[%.6f, %.6f]'%(a,b),'t %.0f rss %d'%(time.time()-T0,rs())); X=Lc=C=op=None
        l0,h0=min(x[0] for x in ends),max(x[1] for x in ends); lg('   true f %.6f'%(1-(1+l0)/(1+h0))); d=h0-l0; lo,hi=l0-.005*d,h0+.005*d
    else: lo,hi=float(sys.argv[2]),float(sys.argv[3])
    if os.environ.get('CONTROL')=='1': d=hi-lo; lg('CONTROL interval narrower by 3 per cent at both ends: proved =',proved(lo+.03*d,hi-.03*d,False)[0],'(must be False)')
    ok,sm=proved(lo,hi); lg('RESULT direct2 %s r %.6f legs %d E/T in [%.6f, %.6f] %s f <= %.6f, largest shift/diagonal %.1e, t %.0f rss %d'%(sys.argv[1],r,n,lo,hi,'PROVED (rounding bounds)' if ok else 'NOT PROVED',1-(1+lo)/(1+hi),sm,time.time()-T0,rs()))
