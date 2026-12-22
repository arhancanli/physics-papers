"""EXACT CERTIFICATE FOR THE BLOCK OF TWO PLAQUETTES (Table 1), PROGRAM B.   usage: python3 two_plaquettes_b.py U_num U_den tden [noflux|badgap6|badgap7|badgap8]
No code is shared with two_plaquettes_a.py.  The last argument is a control, a wrong input that must be refused (see there).
Electrons as up (x) down, one-spin matrices from creation matrices.  The block is split by its two reflections into four symmetry classes with integer bases S (columns orthogonal, not normalised).
(H1): for approximate eigenvectors V rounded to integers, W=V^T(S^T H S-s S^T S)V is computed exactly (FLINT integers); if W is strictly diagonally dominant, V is invertible and by Sylvester's law
the number of levels below s is the number of negative diagonal entries.   N=9 is done directly; for the other N>8 the particle-hole map is checked as an exact matrix identity.
(H2), Delta: X=sum_j 2p_j Z1_j Z2_j^T (alternating-direction iteration, rounded to integers).  The Frobenius norm of k1 X+X k2-R1 R2^T comes exactly from Gram matrices over the integers."""
import sys, time, itertools, numpy as np, scipy.sparse as ss
from fractions import Fraction as Fr
from math import isqrt, log, ceil
from flint import fmpz_mat
T0=time.time(); un,ud,td=map(int,sys.argv[1:4]); mode=sys.argv[4] if len(sys.argv)>4 else ''; U=Fr(un,ud); h=td.bit_length()-1; assert td==2**h; UU=int(U*2**h); assert UU==U*2**h
def refuse(s): print("B REFUSED:",s); print("RESULT B REFUSED"); sys.exit(1)
def rup(x): return Fr(isqrt(ceil(x*2**200))+1,2**100)
xy=[(0,0),(1,0),(1,1),(0,1),(2,0),(3,0),(3,1),(2,1)]; amp={}
for i,j in itertools.combinations(range(8),2):
    if abs(xy[i][0]-xy[j][0])+abs(xy[i][1]-xy[j][1])==1: amp[i,j]=2**h if (i<4)==(j<4) else 1
assert len(amp)==10; par=[(-1)**(x+y) for x,y in xy]; dets=[list(itertools.combinations(range(8),k)) for k in range(9)]; pos=[{t:i for i,t in enumerate(l)} for l in dets]
def creat(x,k):
    r,c,v=[],[],[]
    for j,t in enumerate(dets[k]):
        if x not in t: r.append(pos[k+1][tuple(sorted(t+(x,)))]); c.append(j); v.append((-1)**sum(y<x for y in t))
    return ss.csr_matrix((v,(r,c)),shape=(len(dets[k+1]),len(dets[k])),dtype=np.int64)
CR=[[creat(x,k) for x in range(8)] for k in range(8)]
def K1(k):
    M=ss.csr_matrix((len(dets[k]),)*2,dtype=np.int64)
    if k: 
        for (i,j),t in amp.items(): A=CR[k-1][i]@CR[k-1][j].T; M=M-t*(A+A.T)
    return M
KK=[K1(k) for k in range(9)]; occ=[np.array([[x in t for x in range(8)] for t in l],dtype=np.int64).reshape(len(l),8) for l in dets]; Id=lambda k:ss.identity(len(dets[k]),dtype=np.int64,format='csr')
def ham(u,d): return (ss.kron(KK[u],Id(d))+ss.kron(Id(u),KK[d])+ss.diags(UU*(occ[u]@occ[d].T).ravel(),dtype=np.int64)).tocsr().astype(np.int64)
for k in range(9):                                                              # particle-hole map c*_x -> parity_x c_x on one spin, as an exact intertwiner
    J=np.zeros((len(dets[8-k]),len(dets[k])),dtype=np.int64)
    for j,t in enumerate(dets[k]):
        v=np.array([1],dtype=np.int64); m=8
        for x in reversed(t): m-=1; v=par[x]*(CR[m][x].T@v)
        J[:,j]=v
    assert (J@J.T==np.eye(len(J),dtype=np.int64)).all() and (KK[8-k]@J==J@KK[k]).all()
def refl(pi,k):                                                                 # second quantisation of a site permutation: index and sign
    ix,sg=[],[]
    for t in dets[k]: q=[pi[x] for x in t]; ix.append(pos[k][tuple(sorted(q))]); sg.append((-1)**sum(q[i]>q[j] for i in range(k) for j in range(i+1,k)))
    return np.array(ix),np.array(sg)
site={c:i for i,c in enumerate(xy)}; P1=[site[3-x,y] for x,y in xy]; P2=[site[x,1-y] for x,y in xy]
def act(pi,u,d): (i,s),(j,t)=refl(pi,u),refl(pi,d); n=len(j); return (i[:,None]*n+j[None,:]).ravel(),(s[:,None]*t[None,:]).ravel()
def classes(u,d,H):
    i1,s1=act(P1,u,d); i2,s2=act(P2,u,d); n=len(i1)
    for i,s in ((i1,s1),(i2,s2)): G=ss.csr_matrix((s,(i,np.arange(n))),shape=(n,n),dtype=np.int64); assert abs(G@H-H@G).nnz==0
    i3=i1[i2]; s3=s1[i2]*s2; rep=np.minimum(np.minimum(np.arange(n),i1),np.minimum(i2,i3))==np.arange(n); out=[]; tot=0
    for c1 in (1,-1):
        for c2 in (1,-1):
            j=np.nonzero(rep)[0]; m=len(j); S=ss.csr_matrix((np.concatenate([np.ones(m,dtype=np.int64),c1*s1[j],c2*s2[j],c1*c2*s3[j]]),(np.concatenate([j,i1[j],i2[j],i3[j]]),np.tile(np.arange(m),4))),shape=(n,m),dtype=np.int64).tocsc()
            S.eliminate_zeros(); S=S[:,np.asarray(abs(S).sum(0)).ravel()>0]; g=S.T@S; assert abs(g-ss.diags(g.diagonal(),dtype=np.int64)).nnz==0; out.append((S,g.diagonal())); tot+=S.shape[1]
    assert tot==n; return out
sec={N:((N+1)//2,N//2) for N in range(9)}; sec[9]=(5,4); HS={}; CL={}; EV={}
for N,(u,d) in sec.items():
    H=HS[N]=ham(u,d); CL[N]=classes(u,d,H); EV[N]=[]
    for S,g in CL[N]:
        if S.shape[1]==0: EV[N].append((np.zeros(0),np.zeros((0,0)))); continue
        M=(S.T@H@S).toarray()/2.**h; r=1/np.sqrt(g); w,V=np.linalg.eigh(M*r[:,None]*r[None,:]); EV[N].append((w,V*r[:,None]))
lev={N:np.sort(np.concatenate([w for w,_ in EV[N]])) for N in sec}; muf=(lev[8][0]-lev[6][0])/2; cf=lev[6][0]-6*muf; Uf=float(U)
tab=sorted([(x-muf*N-cf,N) for N in sec for x in lev[N][:3]]+[(x+Uf*(8-N)-muf*(16-N)-cf,16-N) for N in range(7) for x in lev[N][:3]]); gp=tab[2][0]
if {tab[0][1],tab[1][1]}!={6,8} or gp<1e-6: refuse("(H1): lowest levels %s"%[(round(float(a),6),N) for a,N in tab[:3]])
print("B: U=%s t'=1/%d guide: mu=%.10f next levels %s; particle-hole and reflections checked exactly [%.0fs]"%(U,td,muf,[(round(float(a),6),N) for a,N in tab[2:5]],time.time()-T0),flush=True)
def fz(A): return fmpz_mat(A.shape[0],A.shape[1],A.ravel().tolist())
low={}
for N in sec:
    want=1 if N in (6,8) else 0; s=int(np.floor((lev[N][want]-0.01*gp*(-3 if mode=='badgap%d'%N else 1))*2**20)); neg=0; worst=9.
    for (S,g),(w,V) in zip(CL[N],EV[N]):
        if S.shape[1]==0: continue
        M=(S.T@HS[N]@S)*2**(20-h)-ss.diags(s*g,dtype=np.int64).tocsr(); VI=np.rint(V*2.**40).astype(np.int64); hi=VI>>20; lw=VI&(2**20-1); assert int(abs(M).sum(1).max())*max(2**20,int(abs(hi).max()))<2**63; W=(fz(VI.T)*fz((M@hi).astype(object)*2**20+(M@lw).astype(object))).tolist()
        for i,row in enumerate(W):
            dg=int(row[i]); off=sum(abs(int(t)) for t in row)-abs(dg)
            if abs(dg)<=off: refuse("not diagonally dominant, N=%d"%N)
            neg+=dg<0; worst=min(worst,abs(dg)/(off+1))
    if neg!=want: refuse("N=%d: %d levels below the shift, wanted %d"%(N,neg,want))
    low[N]=Fr(s,2**20); print("B: N=%d dim %d: exactly %d level(s) below %.9f (diagonal/off-diagonal >= %.0f) [%.0fs]"%(N,HS[N].shape[0],neg,s/2**20,worst,time.time()-T0),flush=True)
fv={}; E={}; dE={}; dv={}; B45=2**45
for N in (6,8):
    c=min(range(4),key=lambda c:EV[N][c][0][0]); f=CL[N][c][0]@EV[N][c][1][:,0]; f/=np.linalg.norm(f); F=np.rint(f*B45).astype(np.int64); y=[int(t) for t in HS[N]@F]; F1=[int(t) for t in F]; nn=sum(t*t for t in F1); E[N]=Fr(round(Fr(sum(a*b for a,b in zip(F1,y)),nn*2**h)*2**64),2**64)
    r2=sum((Fr(a,2**h)-E[N]*b)**2 for a,b in zip(y,F1)); dE[N]=rup(r2/nn); assert E[N]+dE[N]<low[N]; w=rup(r2)/B45/(low[N]-E[N]); nr=rup(Fr(nn,B45**2)); dv[N]=abs(nr-1)+Fr(1,2**90)+2*w; fv[N]=F
mu=(E[8]-E[6])/2; c0=E[6]-6*mu; ds=20*(dE[6]+dE[8]); sg=lambda N:mu*N+c0; gam={N:low[N]-sg(N)-ds for N in sec}
for N in range(7): gam[16-N]=(low[N] if N!=6 else E[6]-dE[6])+U*(8-N)-sg(16-N)-ds
assert set(gam)==set(range(17)); Gam=min(gam.values()); DV=max(dv.values()); assert Gam>0
# singlets: |S+ f|^2 = S(S+1) is 0 or >=2
Sp=0
for N in (6,8): k=N//2; F=fv[N].reshape(len(dets[k]),-1).astype(object); t=sum(CR[k][x].toarray().astype(object)@F@CR[k-1][x].toarray().astype(object) for x in range(8)); Sp=max(Sp,rup(Fr(int((t*t).sum()),B45**2))); assert Sp+5*dv[N]<Fr(7,5)
print("B: (H1) PROVED: v0=%.10f +- %.0e, Gamma=%.9f for all N=0..16 (worst N=%d), gamma_5,7,9 >= %.6f %.6f %.6f, f_-,f_+ singlets, |S+f~|<=%.0e, |f-f~|<=%.1e"%(float(U/2-mu),float(ds),float(Gam)-5e-10,min(gam,key=gam.get),*[float(gam[N])-5e-7 for N in (5,7,9)],float(Sp),float(DV)),flush=True)
F6=fv[6].reshape(56,56); F8=fv[8].reshape(70,70); D=0
for (i,j) in amp:
    if (i<4)==(j<4):
        s_=1 if xy[i][1]==xy[j][1] else -1
        for x,y in ((i,j),(j,i)): t=(CR[3][x].T@F8)@CR[3][y].toarray(); D+=s_*sum(int(a)*int(b) for a,b in zip(F6.ravel(),np.asarray(t).ravel()))
D=abs(Fr(D,B45**2)); eD=48*DV; assert D>eD; print("B: c_Phi = %.8f +- %.0e"%(float(2*D),float(2*eD)),flush=True)
flat=lambda l:np.array([np.asarray(t).ravel() for t in l]).T
a=flat([F8@CR[3][x].toarray() for x in range(8)]); b=flat([CR[3][x]@F6 for x in range(8)]); p=flat([CR[4][x]@F8 for x in range(8)]); d=flat([F6@CR[2][x].toarray() for x in range(8)])    # sectors (4,3),(4,3),(5,4),(3,2)
tau=[par[x] if mode=='noflux' else 1 for x in range(8)]; glo=min(float(gam[N]) for N in (5,7,9)); Lam=float(max(lev[N][-1]-muf*N-cf for N in (5,7,9))); JJ=ceil(3.6*log(4*Lam/glo)); pj=[int(round(glo*(Lam/glo)**((j+.5)/JJ)*2**34)) for j in range(JJ)]     # shifts, units 2^-34
def seq(N,R):                                                                   # integer matrix [kZ | Z | R], units 2^-80, 2^-40, 2^-45
    Vs=R/float(B45); sh=muf*N+cf; bas=[(S@V,w-sh) for (S,_),(w,V) in zip(CL[N],EV[N])]; co=[Psi.T@Vs for Psi,_ in bas]; Z=[]
    for q in pj:
        qf=q/2.**34; z=[c/(w[:,None]+qf) for c,(_,w) in zip(co,bas)]; Z.append(sum(Psi@t for (Psi,_),t in zip(bas,z))); co=[c-2*qf*t for c,t in zip(co,z)]
    Z=np.rint(np.hstack(Z)*2.**40); assert abs(Z).max()<2**47; Z=Z.astype(np.int64); assert int(abs(HS[N]).sum(1).max())*int(abs(Z).max())<2**62
    si=round(sg(N)*2**40); kZ=(HS[N]@Z).astype(object)*2**(40-h)-si*Z.astype(object); M=np.hstack([kZ,Z.astype(object),R.astype(object)]); F=fz(M); G=(F.transpose()*F).tolist(); return Z,R,[[int(t) for t in r] for r in G]
SQ={k:seq(N,R) for k,(N,R) in {'a':(7,a),'b':(7,b),'p':(9,p),'d':(5,d)}.items()}; NN={'a':7,'b':7,'p':9,'d':5}; print("B: Gram matrices ready, %d shifts [%.0fs]"%(JJ,time.time()-T0),flush=True)
m=8*JJ; ty=[tau[i%8] for i in range(m)]; cf_=[2*pj[i//8]*ty[i] for i in range(m)]*2+[-tau[x]*2**64 for x in range(8)]; pi=list(range(m,2*m))+list(range(m))+list(range(2*m,2*m+8))                       # residual = [kZ1|Z1|R1] C [Z2|kZ2|R2]^T, units 2^-154
def quad(k1,l1,k2,l2):
    Z1,R1,G1=SQ[k1]; Z2,R2,G2=SQ[k2]; r2=0
    for i in range(2*m+8):
        g1=G1[i]; g2=G2[pi[i]]; r2+=cf_[i]*sum(cf_[j]*g1[j]*g2[pi[j]] for j in range(2*m+8))
    assert r2>=0; g=gam[NN[k1]]+gam[NN[k2]]; sX=0
    for j in range(JJ):                                                         # |X|_F<=sum 2p_j |Z1_j|_F|Z2_j|_F, for the rounding of the shifts sg
        t=lambda G:rup(Fr(sum(G[m+8*j+x][m+8*j+x] for x in range(8)),2**80)); sX+=Fr(2*pj[j],2**34)*t(G1)*t(G2)
    res=rup(Fr(r2,2**308))+(2*ds+Fr(1,2**40))*sX
    A1=(fz(l1.T)*fz(Z1)).tolist(); A2=(fz(l2.T)*fz(Z2)).tolist(); v=sum(cf_[i]*sum(tau[x]*int(A1[x][i])*int(A2[x][i]) for x in range(8)) for i in range(m)); return Fr(v,2**(34+170)),(Fr(501,100)*res+110*DV)/g
q=[quad('b',a,'b',a),quad('p',p,'p',p),quad('b',b,'b',b),quad('p',p,'b',b),quad('a',a,'a',a),quad('d',d,'d',d),quad('a',a,'d',d)]
for i,(x,y) in enumerate(q): print("B: q%d = %.8f +- %.1e"%(i,float(x),float(y)))
J0=4*q[0][0]; eJ=4*q[0][1]; wt=(0,1,1,-2,1,1,-2); Z=2*sum(c*x for c,(x,_) in zip(wt,q)); eZ=2*sum(abs(c)*y for c,(_,y) in zip(wt,q)); l=q[1][0]-q[2][0]+q[4][0]-q[5][0]; el=sum(q[i][1] for i in (1,2,4,5))
if J0<=eJ: refuse("(H2): J0=%.6f is not proved positive"%float(J0))
lo_,hi_=(Z-eZ)/(J0+eJ),(Z+eZ)/(J0-eJ); print("B: J0 = %.8f +- %.1e; %.8f < Delta < %.8f; nu0(d=3) = %.6f +- %.0e"%(float(J0),float(eJ),int(lo_*10**8)/1e8,(int(hi_*10**8)+1)/1e8,float(3*l),float(3*el)))
if hi_>=1: refuse("Delta<1 is not proved: upper end %.8f"%float(hi_))
print("RESULT B OK  U=%s t'=1/%d Gamma>=%.6f Delta<=%.6f  [%.0fs]"%(U,td,int(Gam*10**6)/1e6,(int(hi_*10**6)+1)/1e6,time.time()-T0))
