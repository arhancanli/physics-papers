"""PROGRAM TWO, version of 30 Dec 2026 (rounding errors of condition (3) subtracted row by row, sectors in separate runs; otherwise two.py of 26 Dec) for the half certificates (windows S, T_j; candidate file of mkcert.py / bigcert.py of program ONE).
What is different from verify1.py: own geometry (integers, geo.py) and own tensors (loss1.py), own contraction order; the forms of the 6^g words are never stored: every Kraus row
B_r = sum_w V_rw rho_w is contracted at once with its bond tensor V_r and used at once, Z = L L^T, so B Z B^T = (B L)(B L)^T; errors are bounded by matrix-vector products
with the contraction of absolute values (norm <= largest row sum), not entry by entry. Memory at 10 legs: a few arrays 6^10 instead of 216.
Claim checked (Lemma 1, both signs s): K = t T + s E >= 0 for all labels of both halves, with
  (1) [[VU^T VU, C'],[C'^T, VL^T VL]] >= 0, C' = diag(c) - lU e_N^T - e_N lL^T, c = coefficients of t T + s E in the bond operators N = p + r q, Z = p - r q, |0><s|, |s><0|;
  (2) Z > 0;  (3) S Z G + G Z S - (Phi(Z) + Phi*(Z))/2 > 0.
usage: two.py CANDIDATE.npz [SCALE]     SCALE < 1: both ends of the interval of E/T moved inwards by (1 - SCALE) x its length (control, must fail).   env HALF=U|L|UL, SIGN=p|m|pm, MB, TIMEONLY=1 (contraction of one row and one product)"""
import sys,os,time,itertools,random; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gate; os.environ.setdefault('MB','290')
for v in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','VECLIB_MAXIMUM_THREADS'): os.environ.setdefault(v,os.environ.get('TH','1'))
from loss1 import *
import scipy.linalg as sl; from scipy.linalg import blas
u=2.**-53; rss=lambda:resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3); T0=time.time(); say=lambda *a:print(*a,'| %.0f s %.0f MB'%(time.time()-T0,rss()),flush=True)
CODE=-np.ones((3,3),np.int8); CODE[0,0]=0; CODE[1,1]=CODE[2,2]=1; CODE[0,1]=2; CODE[0,2]=3; CODE[1,0]=4; CODE[2,0]=5
LEGI=np.zeros((9,9))              # inner label: own label of the triangle, spin turned by epsilon (1 -> 2, 2 -> -1)
for _a in range(3):
    for _b in range(3): LEGI[3*(0,2,1)[_a]+(0,2,1)[_b],3*_a+_b]=(1,1,-1)[_a]*(1,1,-1)[_b]
C9=np.arange(9,dtype=np.int8).reshape(3,3)
def faces_of(ns):                        # rows of the patch: row j above the line has n_j faces, centred; the row on the line has m - 1 faces
    c=0 if ns[0]%2 else -1; up=[((c-(n-1)+2*q+1-j)//2,j) for j,n in enumerate(ns,1) for q in range(n)]; m=ns[0]; I=lambda p:2*p[0]+p[1]-1
    return up+[((I(p)+1+p[1])//2,-p[1]) for p in up]+[(k+1,0) for k in range(-(m//2),m-m//2-1)]
class HalfCell:
    def __init__(s,ns,win,g,side,k0=0):
        sfx=win.split('^')[1] if '^' in win else ''; win=win.split('^')[0]; far=len(ns)+1
        P=faces_of(ns); T=TR(P); own={}
        for t in T:
            for e in ordered(t): own.setdefault(e,[]).append(t)
        assert win=='S' or (win[0] in 'LTW' and win[1:2] in ('0','1','2','3') and (len(win)==2 or (win[0] in 'LT' and win[2] in 'sb' and win[3] in '012'))),win; wall=set()
        if len(win)==4: q_=(k0-int(win[1]),0); wall=line(q_,5 if win[2]=='s' else 2,3)-(line(q_,5 if win[2]=='s' else 2,int(win[3])) if win[3]!='0' else set())     # steps of the base line that are not cut: open legs of the cell
        j=3 if win=='S' else int(win[1]); cutl=line((k0,0),3,j)|(set() if win=='S' else line((k0-j,0),1 if win[0]=='W' else 2,3)|line((k0-j,0),5,3)); m=ns[0];     # exactly the edges that the rule guarantees: three steps on both sides of the branch point
        bonds=[frozenset(((k,0),(k+1,0))) for k in range(k0,m-m//2)]; s.cut={e for e in (cutl-wall)|set(bonds[g:]) if e in own}; wall={e for e in wall if e in own}; bonds=bonds[:g]          # an edge at the rim that lies on the base line is cut too
        first=[t for t in own[bonds[0]] if (sum(p[1] for p in t)>0)==(side=='U')][0]; C={first}; st=[first]
        while st:
            t=st.pop()
            for e in ordered(t):
                if len(own[e])==2 and e not in s.cut and e not in bonds and e not in wall:
                    for v in own[e]:
                        if v not in C: C.add(v); st.append(v)
        s.tri=list(C); s.bonds=bonds; legs=[(t,e) for t in C for e in ordered(t) if (len(own[e])==1 or e in wall) and e not in s.cut]
        # order of the legs as in the candidate file: by the angle of the middle of the leg seen from the middle of the half (plane coordinates of the vertices)
        cen=lambda t:(sum(cartesian(p)[0] for p in t)/3,sum(cartesian(p)[1] for p in t)/3); mir=lambda t,e:(lambda a,b:(2*b[0]-a[0],2*b[1]-a[1]))(cen(t),(sum(cartesian(p)[0] for p in e)/2,sum(cartesian(p)[1] for p in e)/2))
        c0=np.mean([cen(t) for t in C],0); ang=lambda l:np.arctan2((cen(l[0])[1]+mir(*l)[1])/2-c0[1],(cen(l[0])[0]+mir(*l)[0])/2-c0[0]); legs.sort(key=ang); s.legid={e:i for i,(t,e) in enumerate(legs)}; s.n=len(legs); s.g=g; s.inn=[all(p[1]==far for p in e) and 'u' in sfx or all(p[1]==-far for p in e) and 'd' in sfx for t,e in legs]
        cnt={}
        for t in C:
            for e in ordered(t): cnt[e]=cnt.get(e,0)+1
        assert all(cnt.get(e,0)<2 for e in wall); s.inner={e for e in cnt if cnt[e]==2 and e not in s.cut and e not in bonds}; s.plan()
    def plan(s):                         # order of the triangles (None = the bond tensor), random greedy search for a small largest array
        rnd=random.Random(3); best=None; links={t:(set(ordered(t))&s.inner)|(set(ordered(t))&set(s.bonds)) for t in s.tri}; links[None]=set(s.bonds); nl={t:sum(1 for e in ordered(t) if e in s.legid) for t in s.tri}; nl[None]=0
        for trial in range(int(os.environ.get('TRIALS','1500'))):
            rest=sorted(s.tri,key=lambda t:sorted(t))+[None]; fr=set(); out=[]; k=0; pk=0; tot=0
            while rest:
                cand=[t for t in rest if fr&links[t]] or ([rnd.choice(rest)] if not out else rest); sz=lambda t:len(fr^links[t])+k+nl[t]; lo=min(map(sz,cand)); t=rnd.choice([t for t in cand if sz(t)<=lo+(rnd.random()<.15)]); rest.remove(t); out.append(t); fr^=links[t]; k+=nl[t]; pk=max(pk,len(fr)+k); tot+=6.**(len(fr)+k)
            if best is None or (pk,tot)<best[:2]: best=(pk,tot,out)
        s.peak,s.tot,s.order=best
    def contract(s,V,r,ab=False,rows=0):
        """V: bond tensor (9,)*g; rows=1: labels of the row open (3 each), columns summed (absolute values)"""
        f=np.abs if ab else (lambda x:x); om=np.diag([1,r,r]).reshape(9); cur=np.ones(()); ax=[]; LR=np.zeros((9,3))
        for y in range(3):
            for z in range(3):
                if CODE[y,z]>=0: LR[:,y if rows!=2 else z]+=np.abs(LEG6[:,CODE[y,z]])
        assert not rows
        for t in s.order:
            if t is None: A=f(V); a=list(s.bonds)
            else:
                A=f(T2); a=[]; k=0
                for e in ordered(t):
                    if e in s.cut: A=np.tensordot(A,om,axes=(k,0)); continue
                    if e in s.legid: A=np.moveaxis(np.tensordot(A,f(LEGI) if s.inn[s.legid[e]] else LEG6,axes=(k,0)),-1,k); a.append(('o',s.legid[e]))
                    elif e in s.bonds: a.append(e)
                    else: A=np.moveaxis(np.tensordot(A,SEL6 if e in ax else f(LEG6),axes=(k,1 if e in ax else 0)),-1,k); a.append(e)
                    k+=1
            con=[e for e in a if e in ax]; cur=np.tensordot(cur,A,axes=([ax.index(e) for e in con],[a.index(e) for e in con])); ax=[e for e in ax if e not in con]+[e for e in a if e not in con]
        return np.transpose(cur,[ax.index(('o',i)) for i in range(s.n)]).reshape(-1)
OPS=lambda r:{'N':np.diag([1.,r,r]),'Z':np.diag([1.,-r,-r]),'u':np.outer([1,0,0],[0,1,0]),'v':np.outer([1,0,0],[0,0,1]),'U':np.outer([0,1,0],[1,0,0]),'V':np.outer([0,0,1],[1,0,0])}
def bondtensor(vec,words,r,side):
    O=OPS(r); X=np.zeros((9,)*len(words[0]))
    for v,w in zip(vec,words):
        if v==0: continue
        a=np.ones(())
        for c in w: a=np.multiply.outer(a,(O[c] if side=='U' else O[c].T).reshape(9).astype(float))
        X+=v*a
    return X
def chol(A,err):                          # A symmetric. err = number: |exact - A| has norm <= err. err = vector (30 Dec 2026): row sums of a symmetric entrywise bound e of |exact - A|; then |x^T(exact - A)x| <= sum_ij e_ij |x_i||x_j| <= sum_i err_i x_i^2 (2|x_i||x_j| <= x_i^2 + x_j^2), so A - diag(err) > 0 is enough. True proves exact > 0
    n=len(A); sh=err+4*(n+3)*u*1.1*float(np.abs(np.diag(A)).sum())+1e-300; i=np.arange(n); A[i,i]-=sh; sh=float(np.max(sh))
    try: L=sl.cholesky(A,lower=True,overwrite_a=True,check_finite=False); return bool(np.isfinite(np.diag(L)).all()),sh
    except np.linalg.LinAlgError: return False,sh
def half(D,side,name,r,g,words,hc):
    n=hc.n; lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n),dtype=np.int8).T; sz=(lab==1).sum(1).astype(int)-(lab==2).sum(1); sec={m:np.nonzero(sz==m)[0] for m in range(-n,n+1)}; KK=(len(hc.order)*2*200+6**g)*u*1.2
    def block(F,m,mp):
        a,b=lab[sec[m]],lab[sec[mp]]; M=np.zeros((len(a),len(b)))
        for z in range(0,len(a),512):
            ix=np.zeros((len(a[z:z+512]),len(b)),np.int32 if n<=11 else np.int64); bad=np.zeros(ix.shape,bool)
            for q in range(n): c=(C9 if hc.inn[q] else CODE)[a[z:z+512,q][:,None],b[:,q][None,:]]; bad|=c<0; ix*=9 if hc.inn[q] else 6; ix+=np.maximum(c,0)
            X=F[ix]; X[bad]=0; M[z:z+512]=X
        return M
    V=D['V'+side+name]; l=D['l'+side+name]; Z={m:D['Z%s%s_%d'%(side,name,m)] for m in sec}; Lz={}; ok=True; zmax=0.
    for m in sec:
        z=Z[m]; assert np.array_equal(z,z.T); L=np.tril(sl.cholesky(z,lower=True)); resid=1.1*(len(z)+3)*u*float((np.abs(L)@(np.abs(L).T@np.ones(len(z)))).max()); Lz[m]=np.asfortranarray(L); a,_=chol(z.copy(),0.); ok&=a; zmax=max(zmax,resid)     # |L L^T - Z| <= resid in norm; (2)
    want=lambda m:SECT is None or m in SECT; R={m:np.zeros((len(x),)*2 if want(m) else (0,0),order='F') for m,x in sec.items()}; E={m:np.zeros(len(x)) for m,x in sec.items()}; maxB=0.
    charge=None
    for i,vec in enumerate(V):
        X=bondtensor(vec,words,r,side); F=hc.contract(X,r); Xa=bondtensor(np.abs(vec),words,r,side); Xa=np.abs(Xa); 
        Xa=sum(np.abs(bondtensor([abs(v)],[w],r,side)) for v,w in zip(vec,words) if v!=0)
        Fa=hc.contract(Xa,r,True); one=np.ones(3**n)
        # charge of the row: the only m - mp with entries
        qs=[q for q in range(-g,g+1) if any(np.any(block(F,m,m-q)) for m in (0,1) if m-q in sec and len(sec[m])*len(sec[m-q])<4e6)] if n<=8 else [chargeof(vec,words,side)]
        assert qs==[chargeof(vec,words,side)]; q=qs[0]
        for m in sec:
            mp=m-q
            if mp not in sec or not (want(m) or want(mp)): continue
            b=block(F,m,mp); ba=block(Fa,m,mp); k=KK+1.2*u*(3*max(b.shape)+2*len(V)+60)
            y=None
            if want(m): y=blas.dtrmm(1.,Lz[mp],np.array(b,order='F',copy=True),side=1,lower=1,overwrite_b=1); R[m]=blas.dsyrk(-.5,y,beta=1.,c=R[m],lower=1,overwrite_c=1)
            if want(mp): y=blas.dtrmm(1.,Lz[m],np.array(b.T,order='F',copy=True),side=1,lower=1,overwrite_b=1); R[mp]=blas.dsyrk(-.5,y,beta=1.,c=R[mp],lower=1,overwrite_c=1)
            del y
            for (mm,mo,B1) in ((m,mp,ba),(mp,m,ba.T)):   # row sums of |B| (|L||L^T| + resid) |B^T|: product error, and the error of L L^T against Z
                w=B1.T@np.ones(B1.shape[0]); La=np.abs(Lz[mo]); E[mm]+=.5*(k*3*(B1@(La@(La.T@w)))+B1@(zmax*w.max()*np.ones(len(w)))*1.0)
    wN=[w=='N'*g for w in words]; lin=[(v if chargeof([1.],[w],side)==0 else 0.) for v,w in zip(l,words)]; assert all(v==0 for v,x in zip(l,lin) if x==0)
    FS=hc.contract(bondtensor(l,words,r,side),r); FG=hc.contract(bondtensor(np.array(wN,float),words,r,side),r); FSa=hc.contract(sum(np.abs(bondtensor([abs(v)],[w],r,side)) for v,w in zip(l,words) if v!=0),r,True); FGa=hc.contract(np.abs(bondtensor(np.array(wN,float),words,r,side)),r,True); worst=9e9; sh=0.
    for m in sec:
        if not want(m): continue
        R[m]=np.tril(R[m])+np.tril(R[m],-1).T; S=block(FS,m,m); S=(S+S.T)/2; G=block(FG,m,m); x=(S@Z[m])@G; R[m]+=x+x.T; Sa=block(FSa,m,m); Sa=(Sa+Sa.T)/2; Ga=block(FGa,m,m); w=np.ones(len(S)); za=np.abs(Z[m]); k=KK+1.2*u*(3*len(S)+60); E[m]+=2*k*3*np.maximum(Sa@(za@(Ga@w)),Ga@(za@(Sa@w)))
        if len(S)<=1200: worst=min(worst,sl.eigvalsh((R[m]+R[m].T)/2)[0])
        a,s1=chol((R[m]+R[m].T)/2,1.05*E[m]); ok&=a; sh=max(sh,s1)
    return ok,worst,sh
def chargeof(vec,words,side):
    qs={sum({'N':0,'Z':0,'u':-1,'v':1,'U':1,'V':-1}[c]*(1 if side=='U' else -1) for c in w) for v,w in zip(vec,words) if v!=0}; assert len(qs)==1,qs; return SIGN*qs.pop()
SIGN=1
SECT=os.environ.get('SECT')      # 30 Dec 2026: list of S_z sectors m (units 1/2) whose condition (3) is checked in this run, e.g. SECT=0,1,-1 ; all runs together must contain all sectors
SECT=set(int(x) for x in SECT.split(',')) if SECT else None
def timing(ns,win,g):
    hc=HalfCell(ns,win,g,'U'); n=hc.n; say('timing: legs',n,'largest array 6^%d'%hc.peak); words=[''.join(w) for w in itertools.product('NZuvUV',repeat=g)]; t=time.time(); F=hc.contract(bondtensor(np.ones(1),['N'*g],1.046875,'U'),1.046875); t1=time.time()-t; t=time.time(); hc.contract(bondtensor(np.ones(1),['N'*g],1.046875,'U'),1.046875,True); t2=time.time()-t; del F
    import math; tri=lambda n,m:sum(math.comb(n,k)*math.comb(n-k,k+m) for k in range(0,(n-m)//2+1)); S=[tri(n,abs(m)) for m in range(-n,n+1)]; d=min(S[n],int(os.environ.get('DMAX','8953'))); L=np.asfortranarray(np.tril(np.random.default_rng(1).normal(size=(d,d)))); b=np.asfortranarray(np.random.default_rng(2).normal(size=(d,d))); t=time.time(); y=blas.dtrmm(1.,L,b,side=1,lower=1,overwrite_b=1); c=blas.dsyrk(-.5,y,lower=1); t3=time.time()-t; rate=2*d**3/t3; tot=sum(4.*a**3 for a in S)*6**g
    print('RESULT timing legs %d: contraction of a row %.1f s, with absolute values %.1f s, matrix products %.1f GFlop/s at %d, all rows of one half and one sign: products %.1f h, contractions %.1f h | %.0f MB'%(n,t1,t2,rate/1e9,d,tot/rate/3600,(t1+t2)*6**g/3600,rss()),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='TIME': timing([int(c) for c in sys.argv[2]],sys.argv[3],int(sys.argv[4])); sys.exit()
    D=np.load(sys.argv[1]); import fields; FL=fields.check(D); sc=float(sys.argv[2]) if len(sys.argv)>2 else 1.; g=int(D['g']); r=float(D['rc']); assert r*2**20==round(r*2**20); ns=[int(c) for c in str(D['rows'])]; win=str(D['window']); words=[''.join(w) for w in itertools.product('NZuvUV',repeat=g)]; good=True
    eN=np.array([float(w=='N'*g) for w in words])
    SG=os.environ.get('SIGN','pm'); T_=lambda x:float(D['t'+x])-(1-sc)*((float(D['tp'])+float(D['tm'])) if 'tp' in D.files and 'tm' in D.files else .06)     # one sign alone: a control shifts t by (1 - SCALE) x .06
    for name,s in (('p',1),('m',-1)):
        if name not in SG: continue
        t=T_(name); m=int(D['m']) if 'm' in D.files else 1; c=np.array([(t if w.startswith('N'*m) else s)*np.prod([{'N':1.,'Z':-1.,}.get(a,2*r) for a in w]) for w in words])
        VU,VL,lU,lL=[D[x+name] for x in ('VU','VL','lU','lL')]; C=np.diag(c)-np.outer(lU,eN)-np.outer(eN,lL)
        B=np.block([[VU.T@VU,C],[C.T,VL.T@VL]]); Ea=np.block([[np.abs(VU).T@np.abs(VU),np.diag(np.abs(c))+np.outer(np.abs(lU),eN)+np.outer(eN,np.abs(lL))],[np.zeros((len(words),)*2),np.abs(VL).T@np.abs(VL)]]); a,sh=chol((B+B.T)/2,2*u*(len(VU)+len(VL)+20)*float((Ea+Ea.T).sum(1).max())); say('(1) sign',name,a,'shift %.1e'%sh); good&=a
    for side in os.environ.get('HALF','UL'):
        hc=HalfCell(ns,win,g,side,int(D['k0']) if 'k0' in D.files else 0); say('half',side,'triangles',len(hc.tri),'legs',hc.n,'Kraus rows',len(D['V'+side+'p']),'largest array 6^%d'%hc.peak,'sum of the arrays %.2g entries'%hc.tot)
        # sign of S_z of the spin operators, once from the forms
        X=hc.contract(bondtensor([1.],['u'+'N'*(g-1)],r,side),r); few=[l for k in range(3) for pos in itertools.combinations(range(hc.n),k) for val in itertools.product((1,2),repeat=k) for l in [[dict(zip(pos,val)).get(i,0) for i in range(hc.n)]]]; few=np.array(few); sz=(few==1).sum(1)-(few==2).sum(1); a0=few[sz==0]; nz=0
        for mm in (1,-1):
            b0=few[sz==mm]; ix=np.zeros((len(b0),len(a0)),np.int64); bad=np.zeros(ix.shape,bool)
            for q in range(hc.n): cc=(C9 if hc.inn[q] else CODE)[b0[:,q][:,None],a0[:,q][None,:]]; bad|=cc<0; ix=ix*(9 if hc.inn[q] else 6)+np.maximum(cc,0)
            Y=X[ix]; Y[bad]=0
            if np.abs(Y).max()>0: assert nz==0; nz=mm
        del X; globals()['SIGN']=nz*(-1 if side=='U' else 1); assert nz
        for name in os.environ.get('SIGN','pm'): o,w,sh=half(D,side,name,r,g,words,hc); good&=o; say('  half',side,'sign',name,'(2),(3)',o,'smallest eigenvalue of (3) %.3g'%w,'largest shift %.1e'%sh)
    part='' if SG=='pm' and os.environ.get('HALF','UL')=='UL' and SECT is None else 'PART half %s sign %s sectors %s '%(os.environ.get('HALF','UL'),SG,sorted(SECT) if SECT else 'all')
    if not ('tp' in D.files and 'tm' in D.files): print('RESULT two',part,FL,'scale',sc,'PROVED (rounding bounds)' if good else 'NOT proved',' '.join('t%s = %.6f'%(x,T_(x)) for x in SG),'| %.0f s %.0f MB'%(time.time()-T0,rss()),flush=True); sys.exit(0)
    tp,tm=T_('p'),T_('m'); print('RESULT two',part+sys.argv[1].split('/')[-1],FL,'scale',sc,'PROVED (rounding bounds)' if good else 'NOT proved','E in [-%.6f, %.6f] T'%(tp,tm),'f <= %.6f'%(1-(1-tp)/(1+tm)+1e-12),'| %.0f s %.0f MB'%(time.time()-T0,rss()),flush=True)
