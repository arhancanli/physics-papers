"""two30s.py CANDIDATE.npz [T] : program TWO (two30.py, imported) on window S with the two exact symmetries, one sign, upper half, sectors m >= 0.
 Conditions (2), (3) are tested by half30.py (31 Dec 2026: rounding errors counted; two30.half has bounds that are too large for 10 legs).
 What is used besides Lemma 1:  (R) rho_(Rw) = R rho_w R^T for every word w (R = rotation by pi on all legs), so with rows in pairs (v, +-Rv), R l = l and Z_(-m) = R Z_m R^T condition (3) for -m is condition (3) for m, conjugated;
 (M) rho^L_w = s_w sigma rho^U_(Pw) sigma^T (sigma = legs in reverse order times (-1)^(labels 2)), so with VL_w = s_w VU_(Pw), lL the same and Z_L := sigma Z_U sigma^T conditions (2), (3) of the lower half are those of the upper half, conjugated.
 Tested here EXACTLY: the two statements for the tensors (integers), the geometry of the mirror image, and the symmetry of the candidate (np.array_equal). Condition (1) is checked with the full small matrix.
 env K0 = another position of w (tests only; it is written into the RESULT line), SECT=0,1,.. (only m >= 0 are allowed), MB, TH. T = another t (control: a false or too sharp statement must be refused). RESULT line: sectors, sign, sha256 of the candidate."""
import sys,os,hashlib,time; H=os.path.dirname(os.path.abspath(__file__)); F30=os.environ.get('F30',H); sys.path[:0]=[H,F30]
import two30 as T; from two30 import *; from half30 import half; from symwords import wordmap,apply,ROT,MIR
def exact_tensors():
    t=np.zeros((3,3,3),int); t[0,0,0]=1; e=np.array([[0,1],[-1,0]]); t[1:,1:,0]=e; t[0,1:,1:]=e; t[1:,0,1:]=e.T            # times sqrt 2 on the singlet entries
    assert np.array_equal(t3[0,0,0],1.) and np.allclose(t3[t!=0]*np.where(np.arange(27).reshape(3,3,3)[t!=0]==0,1,np.sqrt(2)),t[t!=0]) and not t3[t==0].any()
    R=np.array([[1,0,0],[0,0,-1],[0,1,0]]); d=np.diag([1,1,-1]); gg=np.zeros((2,3,3),int); gg[0,1,0]=gg[0,0,1]=1; gg[1,2,0]=gg[1,0,2]=1; assert np.array_equal(gg,g)
    assert np.array_equal(np.einsum('ax,by,cz,xyz->abc',R,R,R,t),t)                                    # singlets are invariant under the rotation
    assert np.array_equal(np.einsum('ax,by,cz,xyz->abc',d,d,d,t).transpose(2,1,0),t)                   # mirror image of a triangle = the triangle with (-1)^(labels 2)
    B=np.einsum('sxy,suv->xyuv',gg,gg)                                                                  # open step = sum_s |g_s><g_s|, (x,y) -> (u,v)
    for X in (R,d): assert np.array_equal(np.einsum('ax,by,cu,dv,xyuv->abcd',X,X,X,X,B),B)
    assert np.array_equal(B.transpose(1,0,3,2),B)                                                       # and it does not change when its two ends are exchanged
    L=[np.outer(np.eye(3,dtype=int)[a],np.eye(3,dtype=int)[b]) for a,b in ((0,1),(0,2),(1,0),(2,0))]; r=[('u',L[0]),('v',L[1]),('U',L[2]),('V',L[3])]; O=dict(r)
    for c,X in r: s,b=ROT[c]; assert np.array_equal(R@X@R.T,s*O[b]); s,b=MIR[c]; assert np.array_equal(d@X.T@d,s*O[b])       # the lower half uses the transposed letter
def exact_geometry(ns,g,k0=0):
    U,L=HalfCell(ns,'S',g,'U',k0),HalfCell(ns,'S',g,'L',k0); mir=lambda p:(p[0]+p[1],-p[1]); mt=lambda t:frozenset(mir(p) for p in t); se=lambda x:{frozenset(t) for t in x}
    assert {mt(t) for t in U.tri}==se(L.tri),'mirror image of the cell'; assert {mt(e) for e in U.legid}==set(L.legid) and all(L.legid[mt(e)]==U.n-1-i for e,i in U.legid.items()),'legs in reverse order'
    assert [mt(e) for e in U.bonds]==list(L.bonds) and {mt(e) for e in U.cut}==set(L.cut),'bonds and cut steps'; assert not any(U.inn) and not any(L.inn)
    for t in U.tri: assert [mt(e) for e in ordered(t)][::-1]==(lambda o:o[(j:=o.index(mt(ordered(t)[2]))):]+o[:j])(ordered(next(x for x in L.tri if frozenset(x)==mt(t))))    # anticlockwise order is reversed
    return U
def rot_block(z,sec,m,lab,pw,pos):
    a=sec[m]; i=pos[np.array([0,2,1])[lab[a]]@pw]; s=(-1.)**(lab[a]==2).sum(1); y=np.empty_like(z); y[np.ix_(i,i)]=z*s[:,None]*s[None,:]; return y
class Cand:                              # file of symfile.py seen as the dictionary of two30.half: blocks -m are made from m, so (2) and (3) for -m are the conjugated conditions
    def __init__(s,f,nm,n):
        s.D=np.load(f); s.files=s.D.files; s.nm=nm; s.lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n),dtype=np.int8).T; sz=(s.lab==1).sum(1).astype(int)-(s.lab==2).sum(1); s.sec={m:np.nonzero(sz==m)[0] for m in range(-n,n+1)}; s.pw=3**np.arange(n)[::-1]; s.pos=np.zeros(3**n,int)
        for m in s.sec: s.pos[s.sec[m]]=np.arange(len(s.sec[m]))
    def __getitem__(s,k):
        if k[:2]=='ZU' and k[4:]!='0' and k[4]=='-': return rot_block(s.D['ZU%s_%s'%(s.nm,k[5:])],s.sec,int(k[5:]),s.lab,s.pw,s.pos)
        return s.D[k]
if __name__=='__main__':
    f=sys.argv[1]; h=hashlib.sha256()
    with open(f,'rb') as fh:
        for b in iter(lambda:fh.read(1<<22),b''): h.update(b)
    sha=h.hexdigest()[:20]; D0=np.load(f); nm='p' if 'VUp' in D0.files else 'm'; s=1 if nm=='p' else -1; g_=int(D0['g']); r=float(D0['rc']); ns=[int(c) for c in str(D0['rows'])]; assert r==67/64 and str(D0['window'])=='S' and int(D0['m'])==1 and int(D0['k0'])==0
    K0=int(os.environ.get('K0','0')); exact_tensors(); hc=exact_geometry(ns,g_,K0); say('exact: tensors and geometry of both symmetries, legs of a half',hc.n)
    words,p,sg=wordmap(g_,ROT); _,pm,sm=wordmap(g_,MIR); VU,VL,lU,lL=[D0[x+nm] for x in ('VU','VL','lU','lL')]
    assert np.array_equal(VL,apply(pm,sm,VU)) and np.array_equal(lL,apply(pm,sm,lU)),'mirror image of the rows'; RV=apply(p,sg,VU); assert np.array_equal(apply(p,sg,lU),lU),'l'
    left=list(range(len(VU))); pairs=0
    while left:                          # rows: v with Rv = +-v, or pairs v, +-Rv
        i=left.pop(0)
        if np.array_equal(RV[i],VU[i]) or np.array_equal(RV[i],-VU[i]): continue
        j=[j for j in left if np.array_equal(VU[j],RV[i]) or np.array_equal(VU[j],-RV[i])]; assert j,'row without partner'; left.remove(j[0]); pairs+=1
    C=Cand(f,nm,hc.n); z0=C['ZU%s_0'%nm]; assert np.array_equal(z0,z0.T) and np.array_equal(rot_block(z0,C.sec,0,C.lab,C.pw,C.pos),z0),'Z_0'; say('exact: candidate, rows',len(VU),'pairs',pairs); del z0
    t=float(sys.argv[2]) if len(sys.argv)>2 else float(D0['t'+nm]); eN=np.array([float(w=='N'*g_) for w in words]); c=np.array([(t if w[0]=='N' else s)*np.prod([{'N':1.,'Z':-1.}.get(a,2*r) for a in w]) for w in words]); K=np.diag(c)-np.outer(lU,eN)-np.outer(eN,lL)
    B=np.block([[VU.T@VU,K],[K.T,VL.T@VL]]); Ea=np.block([[np.abs(VU).T@np.abs(VU),np.diag(np.abs(c))+np.outer(np.abs(lU),eN)+np.outer(eN,np.abs(lL))],[np.zeros((len(words),)*2),np.abs(VL).T@np.abs(VL)]]); good,sh=chol((B+B.T)/2,2*u*(len(VU)+len(VL)+20)*float((Ea+Ea.T).sum(1).max())); say('(1) sign',nm,good,'shift %.1e'%sh)
    T.SECT=set(range(hc.n+1)) if T.SECT is None else T.SECT; assert all(0<=m<=hc.n for m in T.SECT)
    X=hc.contract(bondtensor([1.],['u'+'N'*(g_-1)],r,'U'),r); few=np.array([[dict(zip(q,val)).get(i,0) for i in range(hc.n)] for k in range(3) for q in itertools.combinations(range(hc.n),k) for val in itertools.product((1,2),repeat=k)]); sz=(few==1).sum(1)-(few==2).sum(1); a0=few[sz==0]; nz=0      # sign of S_z, as in two30.py
    for mm in (1,-1):
        b0=few[sz==mm]; ix=np.zeros((len(b0),len(a0)),np.int64); bad=np.zeros(ix.shape,bool)
        for q in range(hc.n): cc=CODE[b0[:,q][:,None],a0[:,q][None,:]]; bad|=cc<0; ix=ix*6+np.maximum(cc,0)
        Y=X[ix]; Y[bad]=0
        if np.abs(Y).max()>0: assert nz==0; nz=mm
    del X; assert nz; T.SIGN=-nz
    o,w,sh=half(C,'U',nm,r,g_,words,hc) if good or len(sys.argv)<3 else (False,0.,0.); good&=bool(o); say('  (2), (3)',o,'smallest eigenvalue of (3) %.4g'%w,'largest shift %.1e'%sh)
    print('RESULT twosym rows',str(D0['rows'])+('k%d'%K0 if K0 else ''),'bonds',g_,'legs',2*hc.n,'sign',nm,'sectors',','.join(map(str,sorted(T.SECT))),'of 0..%d'%hc.n,'t %.6f'%t,'sha',sha,'PART PROVED' if good else 'NOT proved','| %.0f s %.0f MB'%(time.time()-T0,rss()),flush=True)
