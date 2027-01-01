"""PROGRAM ONE, version of 30 Dec 2026 (rounding errors subtracted row by row; otherwise verify1.py of 26 Dec). Checks a candidate of mkcert.py with a-priori rounding bounds (IEEE double, u = 2^-53). No square roots of the forms: rho_w = exact half forms, G = rho_N, everything un-normalised.
Claim proved if all lines say True: K = sum_w c_w rhoU_w x rhoL_w^T >= 0 with c = t T + s E (s = 1, -1), so -t_p T <= E <= t_m T on ALL labels (both parities), f <= 1 - (1-t_p)/(1+t_m).
 (1) B = [[VU^T VU, C'],[C'^T, VL^T VL]] >= 0, C' = diag(c) - lU e_N^T - e_N lL^T;  (2) Z > 0;  (3) R = S Z G + G Z S - (Phi(Z)+Phi*(Z))/2 > 0, S = symmetric part of sum l_w rho_w, Phi(Z) = sum_r (sum_w V_rw rho_w) Z (..)^T.
usage: verify1.py CANDIDATE.npz [SCALE]   SCALE < 1 multiplies t (control: must fail)"""
import sys,os,itertools,time,tempfile,shutil,atexit; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gate; from cells import *
from concurrent.futures import ThreadPoolExecutor
POOL=ThreadPoolExecutor(int(os.environ.get('TH','1'))); u0=2.**-53; lg=lambda *a:print(*a,flush=True); F8=np.float64
import mmap,multiprocessing as mp_
PROC=int(os.environ.get('PROC','1'))
def shared(shape,d): b=mmap.mmap(-1,max(8,int(np.prod(shape,dtype=np.int64))*np.dtype(d).itemsize)); return np.frombuffer(b,dtype=d,count=int(np.prod(shape,dtype=np.int64))).reshape(shape)
def forkmap(f,tasks):
    global _F; _F=f
    with mp_.get_context('fork').Pool(PROC) as P: return P.map(_call,tasks,chunksize=1)
def _call(a): return _F(a)
def words(g): return [''.join(w) for w in itertools.product('NZuvUV',repeat=g)]
TRW=str.maketrans('uvUV','UVuv'); QW={'N':0,'Z':0,'u':-1,'v':1,'U':1,'V':-1}     # change of S_z (in units 1/2) of the outer labels: u=|0><1| at the bond etc. (sign fixed by the test below)
def tensor(H,word,ab):
    """double contraction in the order of H.net; ab: absolute values everywhere (gives the error bound)"""
    cur=None; f=(lambda x:np.abs(x)) if ab else (lambda x:x)
    for T,ax in H.net64:
        a2=list(ax); T=f(T)
        for t in ax:
            if t[0]=='b': j=a2.index(t); T=np.tensordot(T,f(word[t[1]]).reshape(9),(j,0)); a2.pop(j)
        if cur is None: cur,ca=T,a2
        else: con=[a for a in a2 if a in ca]; cur=np.tensordot(cur,T,([ca.index(a) for a in con],[a2.index(a) for a in con])); ca=[a for a in ca if a not in con]+[a for a in a2 if a not in con]
    return np.append(np.transpose(cur,[ca.index(('o',q)) for q in range(H.n)]).reshape(-1),0.)
def net64(H,V,cut,bonds,rc):
    """the net of Half once more in double precision (own loop; float32 entries of H.net are not used)"""
    S=set(V); oi={l:q for q,l in enumerate(H.outer)}; N=[]
    for v in H.V:
        T=np.einsum('abc,def->adbecf',TV,TV); ax=[]
        for k,w in enumerate(nbs(v)):
            e=edge(w,v)
            if e in cut: M=op1('N',rc)[None]; ax.append(('c',v,w))
            elif e in bonds: M=np.eye(9).reshape(9,3,3); ax.append(('b',bonds.index(e)))
            elif w in S: M=RI if v<w else np.tensordot(BF,RI,1); ax.append(('e',e))
            else: M=RINN if INNER[0](v,w) else RO; ax.append(('o',oi[(v,w)]))
            T=np.moveaxis(np.tensordot(M,T,([1,2],[2*k,2*k+1])),0,2*k)[(slice(None),)*(2*k+1)+(None,)]
        T=T.reshape([T.shape[0],T.shape[2],T.shape[4]]); a2=[a for a in ax if a[0]!='c']; N.append((T.reshape([T.shape[i] for i,a in enumerate(ax) if a[0]!='c']),a2))
    return N
class HalfForm:
    def __init__(s,V,cut,bonds,rc,tmp,transpose):
        s.H=Half(V,cut,bonds,rc); s.H.net64=net64(s.H,V,set(cut),list(bonds),rc); n=s.n=s.H.n; g=len(bonds); s.W=words(g); s.tr=transpose
        lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n)).T; sz=(lab==1).sum(1)-(lab==2).sum(1); s.sec={m:np.nonzero(sz==m)[0] for m in range(-n,n+1)}; s.dig=lab; s.sz=int(np.prod(s.H.shp,dtype=np.int64))
        s.K=len(s.H.V)*(36*6+8)+40; s.grp=os.environ.get('GROUP')=='1'
        if s.grp: s.mm=[{},{}]; return
        RAM=os.environ.get('RAM')=='1' or PROC>1; mk=(lambda f,d:shared((len(s.W),s.sz+1),d)) if RAM else (lambda f,d:np.memmap(tmp+f,dtype=d,mode='w+',shape=(len(s.W),s.sz+1))); s.mm=[mk('a',F8),mk('b',F4)]
        def one(a):
            i,w=a; ww=w.translate(TRW) if transpose else w; ops=[op1(c,rc) for c in ww]; s.mm[0][i]=tensor(s.H,ops,False); s.mm[1][i]=tensor(s.H,ops,True)*(1+1e-6)
            return 0
        forkmap(one,list(enumerate(s.W))) if PROC>1 else list(POOL.map(one,enumerate(s.W)))
        s.K=len(s.H.V)*(36*6+8)+40      # roundings along one path of the contraction (generous)
    def load(s,ws):
        """GROUP=1: only these words are kept (double precision, and single precision for the absolute values)"""
        if not s.grp or set(ws)<=set(s.mm[0]): return
        s.mm=[{},{}]; A,B=(shared((len(ws),s.sz+1),d) for d in (F8,F4))
        def one(k):
            w=s.W[ws[k]]; w=w.translate(TRW) if s.tr else w; ops=[op1(c,s.H.rc) for c in w]; A[k]=tensor(s.H,ops,False); B[k]=tensor(s.H,ops,True)*(1+1e-6); return 0
        forkmap(one,list(range(len(ws)))) if PROC>1 else list(POOL.map(one,range(len(ws))))
        for k,i in enumerate(ws): s.mm[0][i]=A[k]; s.mm[1][i]=B[k]
    def idx(s,m,mp):
        r,c=s.dig[s.sec[m]],s.dig[s.sec[mp]]; ix=np.zeros((len(r),len(c)),np.int64); bad=np.zeros((len(r),len(c)),bool)
        for q in range(s.n): cd=(CODE9 if s.H.shp[q]==9 else CODE)[r[:,q][:,None],c[:,q][None,:]]; bad|=cd<0; ix=ix*s.H.shp[q]+np.maximum(cd,0)
        ix[bad]=s.sz; return ix
    def stack(s,m,mp,ws): ix=s.idx(m,mp).ravel(); d=(len(s.sec[m]),len(s.sec[mp])); return np.stack(list(POOL.map(lambda i:np.asarray(s.mm[0][i])[ix].reshape(d),ws))),np.stack(list(POOL.map(lambda i:np.asarray(s.mm[1][i])[ix].reshape(d),ws)))
def chol_ok(A,E):
    """A computed symmetric matrix, |exact - A| <= E entrywise: True proves exact > 0. Shift: norm of E plus the rounding of the factorisation (Rump 2006)"""
    A=(A+A.T)/2; n=len(A); d=1.1*np.maximum(E.sum(1),E.sum(0))+4*(n+3)*u0*float(np.abs(np.diag(A)).sum())*1.1+1e-300; sh=float(d.max())      # 30 Dec 2026: E entrywise and symmetric (or bounded by its row and column sums): |x^T e x| <= sum_i d_i x_i^2, so A - diag(d) > 0 is enough
    try: L=np.linalg.cholesky(A-np.diag(d)); return bool(np.all(np.isfinite(L))),sh
    except np.linalg.LinAlgError: return False,sh
def checkhalf(h,V,l,Z):
    """(2) and (3)"""
    n=h.n; ns=len(h.W); ok=True; worst=9.; nN=h.W.index('N'*len(h.W[0])); Va=np.abs(V); sup=[np.nonzero(v)[0] for v in V]; ql={i:sum(QS*QW[c] for c in (w.translate(TRW) if h.tr else w)) for i,w in enumerate(h.W)}; qr=[{ql[i] for i in s} for s in sup]; assert all(len(q)==1 for q in qr),'Kraus operator without definite S_z'; qr=[q.pop() for q in qr]
    R={m:np.zeros((len(x),)*2) for m,x in h.sec.items()}; E={m:np.zeros((len(x),)*2) for m,x in h.sec.items()}; kap=lambda d,nw,nr:1.2*u0*(h.K+nw+3*d+2*nr+60)
    if PROC>1:
        R={m:shared(x.shape,F8) for m,x in R.items()}; E={m:shared(x.shape,F8) for m,x in E.items()}; lock={m:mp_.get_context('fork').Lock() for m in R}; CH=int(os.environ.get('ROWCH','4')); tasks=[]
        for q in sorted(set(qr)):
            rows=[r for r in range(len(V)) if qr[r]==q]
            for m in h.sec:
                if m-q in h.sec: tasks+=[(q,m,tuple(rows[i:i+CH])) for i in range(0,len(rows),CH)]
        tasks.sort(key=lambda a:-len(h.sec[a[1]])*len(h.sec[a[1]-a[0]])*len(a[2]))
        def work(a):
            q,m,rows=a; mp=m-q; ws=[i for i in range(ns) if ql[i]==q]; ix=h.idx(m,mp); k=kap(max(ix.shape),len(ws),len(V)); Zm,Zp=Z[m],Z[mp]; aZp,aZm=np.abs(Zp).astype(F4),np.abs(Zm).astype(F4); r1=np.zeros((len(Zm),)*2); r2=np.zeros((len(Zp),)*2); e1=np.zeros(r1.shape,F4); e2=np.zeros(r2.shape,F4)
            for r in rows:
                b=np.zeros(ix.shape); ba=np.zeros(ix.shape,F4)
                for i in ws:
                    if V[r,i]!=0: b+=V[r,i]*h.mm[0][i][ix]; ba+=F4(abs(V[r,i])*(1+1e-6))*h.mm[1][i][ix]
                r1-=.5*(b@Zp)@b.T; r2-=.5*(b.T@Zm)@b; e1+=(ba@aZp)@ba.T; e2+=(ba.T@aZm)@ba
            fac=.5*k*(1+1e-2)          # single precision products of non-negative numbers: relative error below 1e-2
            with lock[m]: R[m]+=r1; E[m]+=fac*e1
            with lock[mp]: R[mp]+=r2; E[mp]+=fac*e2
            return 0
        assert max(map(len,h.sec.values()))*3*2.**-24<5e-3
        for q0 in sorted(set(qr)): h.load([i for i in range(ns) if ql[i]==q0]); forkmap(work,[a for a in tasks if a[0]==q0])
    for q in (sorted(set(qr)) if PROC==1 else []):
        rows=[r for r in range(len(V)) if qr[r]==q]; ws=[i for i in range(ns) if ql[i]==q]; h.load(ws)
        for m in h.sec:
            mp=m-q
            if mp not in h.sec: continue
            A,Aa=h.stack(m,mp,ws); d,dp=A.shape[1:]; Zm,Zp=Z[m],Z[mp]; k=kap(max(d,dp),len(ws),len(V)); vv=V[rows][:,ws]; B=np.tensordot(vv,A,1); Ba=np.tensordot(np.abs(vv).astype(F4),Aa,1).astype(F8)*(1+1e-3); aZp,aZm=np.abs(Zp),np.abs(Zm)
            for b,ba in zip(B,Ba): R[m]-=.5*(b@Zp)@b.T; E[m]+=.5*k*((ba@aZp)@ba.T); R[mp]-=.5*(b.T@Zm)@b; E[mp]+=.5*k*((ba.T@aZm)@ba)
    ws=[i for i in range(ns) if ql[i]==0]; h.load(ws); assert all(l[i]==0 for i in range(ns) if ql[i]!=0)
    for m in h.sec:
        ix=h.idx(m,m); S=np.zeros(ix.shape); Sa=np.zeros(ix.shape)
        for i in ws:       # MEMORY VERSION (30 Dec, 16:3x): the sum of len(ws) terms is taken one word after the other; kap contains len(ws) as before
            a_,b_=h.mm[0][i][ix],h.mm[1][i][ix].astype(F8)
            if l[i]!=0: S+=l[i]*a_; Sa+=abs(l[i])*b_
            if i==nN: G,Ga=a_,b_
        S=(S+S.T)/2; Sa=(Sa+Sa.T)/2; x=(S@Z[m])@G; R[m]+=x+x.T; xa=(Sa@np.abs(Z[m]))@Ga; E[m]+=kap(len(S),len(ws),len(V))*(xa+xa.T)
        a,s1=chol_ok(R[m],E[m]); b,s2=chol_ok(Z[m],np.zeros_like(Z[m])); ok&=a and b
        if len(S)<450: e=np.linalg.eigvalsh((G+G.T)/2)[0]; worst=min(worst,np.linalg.eigvalsh((R[m]+R[m].T)/2)[0]/e/max(1e-300,1)); 
        s.maxshift=max(getattr(s,'maxshift',0),s1) if (s:=h) else 0
    return ok,worst
def coeff(g,rc,t,s,W,m=1):
    """t T + s E in the bond words: T = the first m steps cut, E = (2 r)^m x (all open) - T"""
    c=[]
    for w in W:
        x=1.
        for a in w: x*={'N':1.,'Z':-1.}.get(a,2*rc)
        c.append((t if w[:m]=='N'*m else s)*x)
    return np.array(c)
if __name__=='__main__':
    D=np.load(sys.argv[1]); sc=float(sys.argv[2]) if len(sys.argv)>2 else 1.; g=int(D['g']); rc=float(D['rc']); assert rc*2**20==round(rc*2**20); ns=[int(c) for c in str(D['rows'])]; U,L,cut,bonds=window(ns,g,str(D['window']),k0=int(D['k0']) if 'k0' in D.files else 0); tmp=tempfile.mkdtemp(prefix='v1_',dir=os.environ.get('TMPD'))+'/'; atexit.register(shutil.rmtree,tmp,True); t0=time.time(); W=words(g); QS=1; good=True
    eN=np.array([float(w=='N'*g) for w in W])
    for name,s in (('p',1),('m',-1)):      # (1), exact coefficients, one 2x6^g matrix for each sign
        t=float(D['t'+name])-(1-sc)*(float(D['tp'])+float(D['tm'])); c=coeff(g,rc,t,s,W,int(D['m']) if 'm' in D else 1); VU,VL,lU,lL=[D[x+name] for x in ('VU','VL','lU','lL')]; C=np.diag(c)-np.outer(lU,eN)-np.outer(eN,lL); B=np.block([[VU.T@VU,C],[C.T,VL.T@VL]]); Ea=np.block([[np.abs(VU).T@np.abs(VU),np.abs(np.diag(c))+np.abs(np.outer(lU,eN))+np.abs(np.outer(eN,lL))],[np.zeros((len(W),)*2),np.abs(VL).T@np.abs(VL)]]); Ea=np.maximum(Ea,Ea.T); a,sh=chol_ok(B,Ea*u0*1.2*(len(VU)+len(VL)+20)); lg(' s',s,'t %.6f'%t,'(1) block matrix',a,'shift %.1e'%sh,'smallest eigenvalue %.2e'%np.linalg.eigvalsh(B)[0]); good&=a
    for half,V in [x for x in (('U',U),('L',L)) if x[0] in os.environ.get('HALF','UL')]:       # (2), (3), one half after the other
        h=HalfForm(V,cut,bonds,rc,tmp+half,half=='L'); i=W.index('u'+'N'*(g-1)); h.load([i]); x=np.abs(h.stack(1,0,[i])[0]).max(); y=np.abs(h.stack(-1,0,[i])[0]).max(); w1=(W[i].translate(TRW) if half=='L' else W[i]); h.qs=1 if (x>0)==(QW[w1[0]]==1) else -1; assert (x>0)!=(y>0); QS=h.qs; lg('half',half,'legs',h.n,'words',len(W),'convention',h.qs,'t %.0f rss %d'%(time.time()-t0,rs()))
        for name in [x for x in 'pm' if x in os.environ.get('SIGN','pm')]:
            Z={m:D['Z%s%s_%d'%(half,name,m)] for m in h.sec}; o,w=checkhalf(h,D['V'+half+name],D['l'+half+name],Z); lg('   half',half,'sign',name,'(2),(3)',o,'smallest eigenvalue of R over the one of G about %.3g'%w,'largest shift %.1e'%h.maxshift,'t %.0f rss %d'%(time.time()-t0,rs())); good&=o
        del h
        for f in 'ab':
            if os.path.exists(tmp+half+f): os.remove(tmp+half+f)
    tp,tm=[float(D['t'+x])-(1-sc)*(float(D['tp'])+float(D['tm'])) for x in 'pm']; part=(os.environ.get('HALF','UL'),os.environ.get('SIGN','pm')); lg('RESULT verify1' if part==('UL','pm') else 'RESULT one PART half %s sign %s'%part,sys.argv[1].split('/')[-1],'scale',sc,'PROVED (rounding bounds)' if good else 'NOT proved','E in [-%.6f, %.6f] T'%(tp,tm),'f <= %.6f'%(F(tp,tm)+1e-12),'t %.0f rss %d'%(time.time()-t0,rs()))
