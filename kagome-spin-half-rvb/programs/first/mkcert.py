"""Candidate for the verifier: windows S, L0, L1, L2 (two halves U, L). Writes for both signs: t, V_U, V_L (rows = Kraus operators over the 216 = 6^g words of N Z u v U V), l_U, l_L, Z blocks by S_z. All numbers are only candidates.
usage: mkcert.py ROWS BONDS WINDOW OUTFILE [T1 T2]   env RC, FAC (t = FAC * smallest t found)"""
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); import gate; from cells import *
lg=lambda *a:print(*a,flush=True); T0=time.time()
def words(g): return [''.join(w) for w in itertools.product('NZuvUV',repeat=g)]
def cg_solve(F,L,J,tol=2e-3,itm=400):
    """-D(Y) = 1, D(Y) = sum a Y a^T - L Y - Y L, conjugate gradients in float64"""
    D8=F4 if os.environ.get('CG32')=='1' else float     # single precision for 9 and more legs (memory); the candidate is only a candidate
    F=[{x:a.astype(D8,copy=False) for x,a in A.items()} for A in F]; L={j:x.astype(D8) for j,x in L.items()}
    def m(Y):
        Z={j:L[j]@Y[j] for j in J}; Z={j:z+z.T for j,z in Z.items()}
        for A in F:
            for (j,jp),a in A.items(): Z[j]-=(a@Y[jp])@a.T
        return Z
    dot=lambda x,y:sum((j+1)*float((x[j]*y[j]).sum()) for j in J); one={j:np.eye(n,dtype=D8) for j,n in J.items()}; Y={j:np.zeros((n,n),D8) for j,n in J.items()}; r=one; p=dict(r); rr=dot(r,r); r0=rr
    for i in range(itm):
        q=m(p); a=rr/dot(p,q); assert a>0,'not negative definite'; a=D8(a); Y={j:Y[j]+a*p[j] for j in J}; r={j:r[j]-a*q[j] for j in J}; n=dot(r,r)
        if max(np.abs(np.linalg.eigvalsh((x+x.T)/2)).max() for x in r.values())<.05: break
        p={j:r[j]+D8(n/rr)*p[j] for j in J}; rr=n
    R=m(Y); return {j:(y+y.T)/2 for j,y in Y.items()},min(np.linalg.eigvalsh((x+x.T)/2)[0] for x in R.values()),i+1,min(np.linalg.eigvalsh(y)[0] for y in Y.values())
def szbasis(n):
    """B[j][m]: orthonormal basis of spin j, S_z = m/2 (columns), rows = labels with this S_z"""
    H=hwbasis(n); lab=np.array(np.unravel_index(np.arange(3**n),(3,)*n)).T; sz=(lab==1).sum(1)-(lab==2).sum(1); sec={m:np.nonzero(sz==m)[0] for m in range(-n,n+1)}; dn=np.zeros((3,3)); dn[2,1]=1
    import scipy.sparse as sp; JM=sp.csr_matrix((3**n,3**n))
    for q in range(n): JM=JM+sp.kron(sp.kron(sp.identity(3**q),sp.csr_matrix(dn)),sp.identity(3**(n-1-q)),'csr')
    B={}
    for j,X in H.items():
        x=X; B[j]={j:x.tocsr()[sec[j]].toarray()}
        for m in range(j-2,-j-1,-2): x=(JM@x)/sqrt((j+m+2)*(j-m)/4); B[j][m]=x.tocsr()[sec[m]].toarray()
    return sec,B
if __name__=='__main__':
    ns=[int(c) for c in sys.argv[1]]; g=int(sys.argv[2]); nm=sys.argv[3]; U,L,cut,bonds=window(ns,g,nm); rc=float(os.environ.get('RC','1.0390625')); FAC=float(os.environ.get('FAC','1.04')); W=words(g); wi={w:i for i,w in enumerate(W)}
    hu,hl=Half(U,cut,bonds,rc),Half(L,cut,bonds,rc); ou=Ops(hu,[rc]*g,log=lg); ow=Ops(hl,[rc]*g,log=lg); ol=ow.transposed(); out={'rc':rc,'g':g,'m':BLOCK,'k0':int(os.environ.get('K0','0')),'rows':sys.argv[1],'window':nm}
    irr={}
    for k,L_ in ou.ops.items():
        irr[k]=[]
        for (typ,al),_ in L_:
            c=[d for kk,d in irreps(typ) if kk==k][al]; irr[k].append({q:np.array([sum(a for a,w in x if ''.join(w)==ww) if any(''.join(w)==ww for _,w in x) else 0. for ww in W]) for q,x in c.items()})
    for sg,name in ((1,'p'),(-1,'m')):
        t,up,keep=edge_t(ou,ol,sg,rounds=int(os.environ.get('ROUNDS','8'))); 
        t1=float(sys.argv[5 if sg==1 else 6]) if len(sys.argv)>6 else None; dl=(FAC-1)*max(abs(up),.01); CT,CE=forms(ou,0); i0=ou.idx[0][('N'*g,0)]; GU,GL=ou.gram(keep[6]),ol.gram(keep[7]); G0U,G0L=ou.gram({j:np.eye(n,dtype=F4) for j,n in ou.mul.items()}),ol.gram({j:np.eye(n,dtype=F4) for j,n in ol.mul.items()})
        while True:                 # the smallest step above the t that was found for which -D is positive definite
            t1_=t1 if t1 is not None else up+dl
            try:
                X_=float(os.environ.get('MIX','.1')); mix=lambda A,B:{k:(1-X_)*A[k]+X_*B[k] for k in A}; _,MU,ML,lU,lL=best(mix(GU,G0U),mix(GL,G0L),{k:t1_*CT[k]+sg*CE[k] for k in CT},i0); eps=float(os.environ.get('EPS','2e-5'))
                for half,o,M,l,h in (('U',ou,MU,lU,hu),('L',ol,ML,lL,hl)):
                    M={k:(m+m.T)/2+eps*np.eye(len(m))*max(1.,np.trace(m)/len(m)) for k,m in M.items()}; Y,mn,it,ymin=cg_solve(o.combine(M),o.linear(l),o.mul); lg('  sign',sg,half,'t found %.5f used %.5f'%(up,t1_),'smallest eigenvalue of -D(Y) %.4f'%mn,'steps',it,'smallest of Y %.3g'%ymin)
                    V=[]
                    for k,m in M.items():
                        e,Q=np.linalg.eigh(m)
                        for r in range(len(e)):
                            if e[r]<=0: continue
                            for q in irr[k][0]: V.append(sqrt(e[r])*sum(Q[i,r]*irr[k][i][q] for i in range(len(e))))
                    lw=sum(l[i]*irr[0][i][0] for i in range(len(l))); out['V'+half+name]=np.array(V); out['l'+half+name]=lw; sec,B=szbasis(h.n); Wh=(ou if half=='U' else ow).W
                    for m in sec: z=sum((B[j][m]@Wh[j].astype(float))@Y[j].astype(float)@(B[j][m]@Wh[j].astype(float)).T for j in B if m in B[j]); out['Z%s%s_%d'%(half,name,m)]=(z+z.T)/2
                t1=t1_; break
            except AssertionError as e:
                if 'not negative' not in str(e): raise
                dl*=1.6; lg('  larger step',dl); assert dl<.2
        out['t'+name]=t1
    np.savez(sys.argv[4],**out); lg('RESULT mkcert',sys.argv[1:4],'t',out['tp'],out['tm'],'f if verified %.5f'%F(out['tp'],out['tm']),'t %.0f rss %d'%(time.time()-T0,rs()))
