# second-S: windows of the RVB patch from the text of the theorem (v5, section 1), forms as matrix product operators.
# Own geometry, own tensors.  Order of the triangles: turning like the hand of a clock round the tip O of the cut line.
import numpy as np, math, sys, os, resource
def rss(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss*(1024 if sys.platform.startswith('linux') else 1)/1e6   # MB
def guard(where=''):
    if rss()>float(os.environ.get('RSSMAX','300')): print('MEMORY LIMIT %.0f MB %s'%(rss(),where),flush=True); raise SystemExit(4)
U=[(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
r=67/64
HEX=[(x,0) for x in range(-1,3)]+[(x,1) for x in range(-2,3)]+[(x,2) for x in range(-2,2)]+[(x,-1) for x in range(-1,4)]+[(x,-2) for x in range(0,4)]
def rows_patch(n):                      # smaller patches: 2 = rows |y|<=1 (5 | 4 | 5 hexagons, 18 legs); 14 = rows 3 | 2 | 3 (14 legs); 16 = rows 4 3 | 3 | 3 4 cut to 4 | 3 | 4
    if n==14: return [(0,0),(1,0),(-1,1),(0,1),(1,1),(0,-1),(1,-1),(2,-1)]
    if n==16: return [(-1,0),(0,0),(1,0),(-2,1),(-1,1),(0,1),(1,1),(-1,-1),(0,-1),(1,-1),(2,-1)]
    if n==17: return [(x+1,y) for (x,y) in rows_patch(16)]   # the same patch, w one step nearer to its left end: three open steps, 16 legs
    return [h for h in HEX if abs(h[1])<n]
add=lambda p,q:(p[0]+q[0],p[1]+q[1])
def pos(p): return (p[0]+p[1]/2, p[1]*math.sqrt(3)/2)
def tri_all(hexes):
    H=set(hexes); T=set()
    for h in H:
        for d in range(6):
            T.add(frozenset([h,add(h,U[d]),add(h,U[(d+1)%6])]))
    return T
def edge(a,b): return frozenset([a,b])
def ccw_edges(t):                       # the three steps of a triangle in anticlockwise order of their midpoints
    v=list(t); c=(sum(pos(p)[0] for p in v)/3,sum(pos(p)[1] for p in v)/3)
    es=[edge(v[0],v[1]),edge(v[1],v[2]),edge(v[2],v[0])]
    def ang(e):
        a,b=[pos(p) for p in e]; return math.atan2((a[1]+b[1])/2-c[1],(a[0]+b[0])/2-c[0])
    return sorted(es,key=ang)
def window(kind,hexes=None):
    H=HEX if hexes is None else hexes
    T=tri_all(H); w=edge((0,0),(1,0)); cut=set()
    line=lambda P,d,n:[edge(add(P,(U[d][0]*i,U[d][1]*i)),add(P,(U[d][0]*(i+1),U[d][1]*(i+1)))) for i in range(n)]
    if kind[0]=='S': cut|=set(line((0,0),3,8))
    else:
        j=int(kind[1]); cut|=set(line((0,0),3,j)); P=(-j,0)
        cut|=set(line(P,2 if kind[0]=='T' else 1,3))|set(line(P,5,3))
    where={}
    for t in T:
        for e in ccw_edges(t): where.setdefault(e,[]).append(t)
    # component of w (w itself connects)
    seen=set(where[w]); st=list(seen)
    while st:
        t=st.pop()
        for e in ccw_edges(t):
            if e in cut: continue
            for t2 in where[e]:
                if t2 not in seen: seen.add(t2); st.append(t2)
    return seen,where,cut,w
def order(kind,hexes=None,beam=400,cell=None):   # order with small fronts (steps between done and not done, w open), found by a beam search
    c0,where,cut,w=window(kind,hexes); cell=sorted(cell if cell else c0,key=lambda t:sorted(t)); ix={t:i for i,t in enumerate(cell)}
    ed=[[] for _ in cell]; hf={}; loose=[0]*len(cell)
    for e,ts in where.items():
        if e in cut: continue
        ts=[ix[t] for t in ts if t in ix]; hf[e]=1
        if len(ts)==1 and len(where[e])==2: loose[ts[0]]+=1
        if len(ts)==2: ed[ts[0]].append(ts[1]); ed[ts[1]].append(ts[0])
    n=len(cell); st=[(0,0,0,())]        # cost, front, mask, order
    for step in range(n):
        new={}
        for c,f,m,o in st:
            for i in range(n):
                if m>>i&1: continue
                k=sum(m>>j&1 for j in ed[i])
                if step and k==0: continue
                f2=f+len(ed[i])-2*k+loose[i]; c2=c+6**f2; m2_=m|1<<i
                if m2_ not in new or new[m2_][0]>c2: new[m2_]=(c2,f2,m2_,o+(i,))
        st=sorted(new.values(),key=lambda x:(x[0],x[2]))[:beam]
    return [cell[i] for i in st[0][3]]
_ORD={}
eps=np.zeros((3,3)); eps[1,2]=1/math.sqrt(2); eps[2,1]=-1/math.sqrt(2)
t3=np.zeros((3,3,3)); t3[0,0,0]=1
for a in range(3):
    for b in range(3):
        t3[a,b,0]+=eps[a,b]; t3[0,a,b]+=eps[a,b]; t3[b,0,a]+=eps[a,b]
# six labels of a double bond: 0:(0,0) 1:sum(s,s) 2:(0,1) 3:(0,2) 4:(1,0) 5:(2,0)  (out,in)
EM=np.zeros((6,3,3)); EM[0,0,0]=1; EM[1,1,1]=EM[1,2,2]=1; EM[2,0,1]=1; EM[3,0,2]=1; EM[4,1,0]=1; EM[5,2,0]=1
RE=np.zeros((6,3,3)); RE[0,1,1]=RE[0,2,2]=1; RE[1,0,0]=1; RE[2,1,0]=1; RE[3,2,0]=1; RE[4,0,1]=1; RE[5,0,2]=1
m2=np.array([0,1,-1])
Q6=np.array([0,0,-1,1,1,-1])            # charge m(out)-m(in) of the own label
CUT=np.diag([1.,r,r])
D3=np.einsum('abc,ABC->aAbBcC',t3,t3)
def leg_ops(mode):                      # matrix 6or1 x 3 x 3 contracted with (a,a') of the triangle
    return {'emit':EM,'recv':RE,'cut':CUT[None]}[mode]
def tri_map(A,es,modes,out,front):
    """sparse maps of the front: dict op -> csr (6^k, 6^k'); new front"""
    import scipy.sparse as sp
    rec=[i for i,m in enumerate(modes) if m=='recv']; emi=[i for i,m in enumerate(modes) if m=='emit' and i not in out]
    rest=[f for f in front if f not in [es[i] for i in rec]]; nf=rest+[es[i] for i in emi]; k=len(front); k2=len(nf)
    pw=lambda n,p:6**(n-1-p)
    # index of the rest labels in old and new numbering
    R=np.array([0]); Rn=np.array([0])
    for f in rest:
        R=(R[:,None]+np.arange(6)[None]*pw(k,front.index(f))).ravel(); Rn=(Rn[:,None]+np.arange(6)[None]*pw(k2,nf.index(f))).ravel()
    maps={}
    for idx in zip(*np.nonzero(A)):
        o=idx[out[0]] if out else 0
        io=sum(int(idx[i])*pw(k,front.index(es[i])) for i in rec); inn=sum(int(idx[i])*pw(k2,nf.index(es[i])) for i in emi)
        maps.setdefault(int(o),[]).append((R+io,Rn+inn,np.full(len(R),A[idx])))
    M={}
    for o,l in maps.items():
        r_=np.concatenate([x[0] for x in l]);c_=np.concatenate([x[1] for x in l]);v_=np.concatenate([x[2] for x in l])
        M[o]=sp.csr_matrix((v_,(r_,c_)),shape=(6**k,6**k2))
    return M,nf
def fcharge(k):
    q=np.array([0])
    for _ in range(k): q=(q[:,None]+Q6[None]).ravel()
    return q
def build(kind,wopen,hexes=None,tol=1e-13,verbose=False,half=None,order_=None,endfront=None,wmode=None):
    """matrix product operator of the form of the window (half=None) or of one half ('U','L'), whose last bond carries the
       labels of the open steps on the line (w,e1,e2 in this order).  Blocks of charge; exact up to tol (relative, Frobenius)."""
    cell,where,cut,w=window(kind,hexes)
    if half:
        up=lambda t: sum(p[1] for p in t)/3>0
        cell={t for t in cell if up(t)==(half=='U')}
    key=(kind,tuple(hexes) if hexes else None,half)
    if key not in _ORD: _ORD[key]=order(kind,hexes,cell=cell)
    F={0:np.ones((1,1))}; front=[]; Wk=[]; QB=[np.array([0])]; legs=[]; done=set(); lognorm=0.; mx=0
    for t in _ORD[key]:
        guard('build'); es=ccw_edges(t); modes=[]
        for e in es:
            nb=[x for x in where[e] if x!=t]
            if e in cut or (e==w and not wopen): modes.append('cut')
            elif not nb or nb[0] not in done: modes.append('emit')
            else: modes.append('recv')
        out=[i for i,e in enumerate(es) if len(where[e])==1 and e not in cut]
        A=np.einsum('aAbBcC,xaA,ybB,zcC->xyz',D3,*[leg_ops(m) for m in modes],optimize=True)
        maps,nf=tri_map(A,es,modes,out,front); qo=fcharge(len(front)); qn=fcharge(len(nf)); mx=max(mx,len(nf))
        Io={q:np.where(qo==q)[0] for q in np.unique(qo)}; In={q:np.where(qn==q)[0] for q in np.unique(qn)}
        if not out:
            F={q:(maps[0][Io[q]][:,In[q]].T@x.T).T for q,x in F.items() if q in In}
        else:
            Fn={};Wb={};Qnew=[]
            rowsof={}
            for q,x in F.items():
                for o,m in maps.items():
                    q2=q-Q6[o]                       # operator charge = - own charge
                    if q2 in In: rowsof.setdefault(int(q2),[]).append((q,o))
            fr=math.sqrt(sum(float((F[q]**2).sum()) for q in F))
            tmp={q2:np.concatenate([(maps[o][Io[q]][:,In[q2]].T@F[q].T).T for q,o in l]) for q2,l in rowsof.items()}
            nM=math.sqrt(sum(float((x**2).sum()) for x in tmp.values()))
            for q2 in sorted(tmp):
                u,s,v=np.linalg.svd(tmp[q2],full_matrices=False); n=int((s>nM*tol*.1).sum())
                if n==0: continue
                Fn[q2]=s[:n,None]*v[:n]/nM; p=0; Qnew+=[q2]*n
                for q,o in rowsof[q2]:
                    a=F[q].shape[0]; Wb[(q,o)]=(q2,u[p:p+a,:n]); p+=a
            Wk.append(Wb); F=Fn; lognorm+=math.log(nM); QB.append(np.array(Qnew)); legs.append(es[out[0]])
        front=nf; done.add(t)
    line=[f for f in (w,edge((1,0),(2,0)),edge((2,0),(3,0))) if f in front]; assert sorted(map(sorted,line))==sorted(map(sorted,front)),front
    # last factor F: to the right bond with the labels of the line in the order w,e1,e2
    k=len(front); perm=np.arange(6**k).reshape([6]*k).transpose([front.index(f) for f in line]).ravel() if k else np.array([0])
    qf=fcharge(k); last=np.zeros((len(QB[-1]),6**k))
    for q,x in F.items(): last[np.ix_(np.where(QB[-1]==q)[0],np.where(qf==q)[0])]=x
    last=last[:,perm]                                # charges: qf is symmetric under permutations of the steps
    # dense site tensors (alpha,6,beta)
    W=[]
    for k_ in range(len(Wk)):
        Wb=Wk[k_]; Wk[k_]=None
        x=np.zeros((len(QB[k_]),6,len(QB[k_+1])))
        for (q,o),(q2,m) in Wb.items(): x[np.ix_(np.where(QB[k_]==q)[0],[o],np.where(QB[k_+1]==q2)[0])]=m[:,None,:]
        W.append(x)
    raw=[x.shape[2] for x in W]
    W[-1]=np.tensordot(W[-1],last,axes=(2,0)); QB[-1]=qf[np.arange(6**k)] if k else np.array([0])
    err=0.
    for k_ in range(len(W)-1,0,-1):
        guard('sweep'); M=W[k_].reshape(W[k_].shape[0],-1); W[k_]=None; qc=(QB[k_+1][None]+Q6[:,None]).ravel(); nrm=np.linalg.norm(M); Us=[];Vs=[];qn=[]
        for q in np.unique(QB[k_]):
            I=np.where(QB[k_]==q)[0]; J=np.where(qc==q)[0]
            if len(J)==0: continue
            u,s,v=np.linalg.svd(M[np.ix_(I,J)],full_matrices=False); n=int((s>nrm*tol).sum()); err+=float((s[n:]**2).sum())/nrm**2
            if n==0: continue
            Us.append((I,u[:,:n]*s[:n])); Vs.append((J,v[:n])); qn+=[q]*n
        a=np.zeros((M.shape[0],len(qn))); b=np.zeros((len(qn),M.shape[1])); p=0
        for (I,u),(J,v) in zip(Us,Vs): n=u.shape[1]; a[I,p:p+n]=u; b[p:p+n][:,J]=v; p+=n
        W[k_]=b.reshape(len(qn),6,-1); W[k_-1]=np.tensordot(W[k_-1],a,axes=(2,0)); QB[k_]=np.array(qn)
    if verbose: print(kind,half or '','open' if wopen else 'cut','triangles',len(cell),'legs',len(W),'front',mx,'raw',raw,'now',[x.shape[2] for x in W],'err %.1e'%math.sqrt(err),'RSS %.0f'%rss(),flush=True)
    WW=[np.einsum('apb,pij->aijb',x,RE) for x in W]
    return WW,QB,lognorm,legs
def dense(WW):
    M=np.ones((1,1,1))
    for x in WW:
        M=np.einsum('oia,apqb->opiqb',M,x,optimize=True); s=M.shape; M=M.reshape(s[0]*3,s[2]*3,s[4])
    return M[:,:,0]
