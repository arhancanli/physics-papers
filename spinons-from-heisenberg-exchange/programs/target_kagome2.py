# Independent check on K4 (sphere) with matrices on the whole space 2^6 x 2^6: projections from P_ij, no singlet vectors by hand.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, itertools, resource, sys
N=12; D=2**N; st=np.arange(D)                 # bits 0-5 arrows, 6-11 spins
E=[(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]; F=[(0,1,3),(0,2,4),(1,2,5),(3,4,5)]
eye=sp.identity(D,format='csr')
dg=lambda d: sp.diags(d.astype(float)).tocsr()
pm=lambda t: sp.csr_matrix((np.ones(D),(t,st)),shape=(D,D))
def P(i,j):
    i+=6;j+=6; d=((st>>i)^(st>>j))&1; return pm(st^(d<<i)^(d<<j))
def nu(v,e): b=(st>>e)&1; return (b==0) if E[e][0]==v else (b==1)
inc=[[e for e in range(6) if v in E[e]] for v in range(4)]
indeg=[sum(nu(v,e).astype(int) for e in inc[v]) for v in range(4)]
C=[];pen=[]
for v in range(4):
    c=dg(indeg[v]==0); q=dg(indeg[v]%2==1)
    for i,j in itertools.combinations(inc[v],2):
        k=[e for e in inc[v] if e not in (i,j)][0]
        c=c+dg(nu(v,i)&nu(v,j)&~nu(v,k))@(eye-P(i,j))/2; q=q+dg(nu(v,i)&nu(v,j))@(eye+P(i,j))/2
    C.append(c);pen.append(q)
nrm=lambda A: abs(A).max()
res=[]
def ck(n,ok,want=True): res.append(bool(ok)==want); print(('ok  ' if res[-1] else 'BAD ')+n+('' if want else ' (control, must fail)'))
ck('C_v commuting projections',max([nrm(c@c-c) for c in C]+[nrm(a@b-b@a) for a in C for b in C])<1e-14)
ck('penalty >= 1-C_v, zero on C_v',all(np.linalg.eigvalsh((p-(eye-c)).toarray())[0]>-1e-12 and nrm(p@c)<1e-14 for p,c in zip(pen[:2],C)))
# W_h from scratch: Pi_h |a+h><a| Pi_h has, for given arrows, rank one on the paired spins; normalise and fix signs by the reference vector of each a
def singlet_vec_signs(a,vs):                  # product of singlets (first index up-down minus down-up) as dict over spin patterns
    out={0:1.}
    for v in vs:
        z=[e for e in inc[v] if ((a>>e)&1)==(0 if E[e][0]==v else 1)]
        if len(z)%2: return None
        if z: out={**{k|1<<z[0]:c/2**.5 for k,c in out.items()},**{k|1<<z[1]:-c/2**.5 for k,c in out.items()}}
    return out
W=[]
for h,f in enumerate(F):
    vs=sorted({v for e in f for v in E[e]}); m=sum(1<<e for e in f); r=[];c=[];d=[]
    for a in range(64):
        A=singlet_vec_signs(a,vs)
        if A is None: continue
        B=singlet_vec_signs(a^m,vs); cov=0
        for k in A: cov|=k
        fr=[i for i in range(6) if not cov>>i&1]
        for bits in range(2**len(fr)):
            b=sum(1<<fr[i] for i in range(len(fr)) if bits>>i&1)
            for k,x in A.items():
                for l,y in B.items(): c.append(a|(k|b)<<6); r.append((a^m)|(l|b)<<6); d.append(x*y)
    W.append(sp.csr_matrix((d,(r,c)),shape=(D,D)))
Pi=[]
for h,f in enumerate(F):
    vs=sorted({v for e in f for v in E[e]}); x=eye
    for v in vs: x=x@C[v]
    Pi.append(x)
ck('W_h = W_h^T, W_h^2 = Pi_h',max(nrm(w-w.T)+nrm(w@w-p) for w,p in zip(W,Pi))<1e-12)
ck('[W_h,W_q] = 0 and [W_h,C_v] = 0 on the whole space',max([nrm(a@b-b@a) for a in W for b in W]+[nrm(a@c-c@a) for a in W for c in C])<1e-12)
ck('W_h without the constraint at one triangle',nrm(W[0]@pm(st^(1<<2))-pm(st^(1<<2))@W[0])<1e-12,False)
# the Hamiltonian with involutions W~ = W_h + (something on 1-Pi_h); take the one of target_kagome.py
sys.path.insert(0,sys.path[0]); import importlib.util,os
spec=importlib.util.spec_from_file_location('tk',os.path.join(os.path.dirname(os.path.abspath(__file__)),'target_kagome.py')); tk=importlib.util.module_from_spec(spec); sys.argv=sys.argv[:1]; spec.loader.exec_module(tk)
g=tk.G(4,E,[list(f) for f in F]); Wt=[]
for h in range(4):
    r=[];d=[]
    for s in range(D):
        ((a,sg),c),=g.Wt(h,{(s&63,s>>6):1}).items(); r.append(a|sg<<6); d.append(c)
    Wt.append(sp.csr_matrix((np.array(d,float),(r,st)),shape=(D,D)))
ck('W~ symmetric involution, W~ Pi = Pi W~ = W',max(nrm(t-t.T)+nrm(t@t-eye)+nrm(t@p-w)+nrm(p@t-w) for t,p,w in zip(Wt,Pi,W))<1e-12)
S=[[None]*6 for _ in range(3)]
for i in range(6):
    b=(st>>(6+i))&1; fl=pm(st^(1<<(6+i)))
    S[2][i]=dg(.5-b); S[0][i]=.5*fl; S[1][i]=-.5j*(fl@dg(1-2*b.astype(float)))   # s_y up=0: |0>-> i|1>, sign fixed below
S[1]=[-x for x in S[1]]
ck('[Sx,Sy]=iSz',nrm(S[0][0]@S[1][0]-S[1][0]@S[0][0]-1j*S[2][0])<1e-14)
H=sum(pen)+sum(eye-t for t in Wt); Tot=[sum(S[a]) for a in range(3)]
ck('H_T invariant under rotations',max(nrm(H@t-t@H) for t in Tot)<1e-12)
ev=np.linalg.eigvalsh(H.toarray()); print('lowest levels of H_T on K4',np.round(ev[:6],6))
ck('one ground state at 0 (sphere), gap > 0',abs(ev[0])<1e-10 and ev[1]>.5)
N_ref=sum(eye-c for c in C)+sum(eye-(p+w)/2 for p,w in zip(Pi,W)); m=np.linalg.eigvalsh((H-.25*N_ref).toarray())[0]; print('lowest eigenvalue of H_T - N/4: %.2e'%m); ck('H_T >= N_ref/4',m>-1e-10)
# spin of a region D of triangles: spins whose arrow points into D
for Dm in ((0,),(0,1),(1,2,3)):
    sel=[sum([nu(v,e).astype(int) for v in Dm if v in E[e]],np.zeros(D,int))>0 for e in range(6)]
    T=[sum(dg(sel[e])@S[a][e] for e in range(6)) for a in range(3)]
    ok=nrm(T[0]@T[1]-T[1]@T[0]-1j*T[2])<1e-13
    tz=T[2].diagonal().real; rot=np.exp(2j*np.pi*tz); par=np.prod([1-2*(indeg[v]%2) for v in Dm],axis=0)
    ck('S_D angular momentum and exp(2 pi i S_D^z) = product of triangle parities, D=%s'%(Dm,),ok and np.allclose(rot,par))
    Q=eye
    for v in Dm: Q=Q@C[v]
    ck('  S_D = 0 when the constraints in D hold',max(nrm(t@Q) for t in T)<1e-12)
print('ALL OK' if all(res) else 'SOME BAD',len(res),'checks, peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
