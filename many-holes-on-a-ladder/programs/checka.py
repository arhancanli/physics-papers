"""PROGRAM A. Checks a certificate for H_L - E_L(0) >= eps N_h + d1 Phi_1 + d3 Phi_3 (all even L >= 2k, all N_h >= 1).
Positive semidefiniteness: numpy Cholesky of M - s with s >= (n+2) 2^-52 trace bound (Rump) + bound for the rounding in forming M.
usage: checka.py SRC cert.npz [damage]"""
import sys; sys.path.insert(0,sys.argv[1]); from tjw import *
from math import isclose
z=dict(np.load(sys.argv[2],allow_pickle=False)); dam=sys.argv[3] if len(sys.argv)>3 else ''; k=int(z['k']);b=int(z['b']);par=[float(v) for v in z['par']];eh=float(z['ehat']);kap=float(z['kappa']);eps=float(z['eps']);d1=float(z['d1']);d3=float(z['d3']);d2=float(z['d2']) if 'd2' in z else 0.;d4=float(z['d4']) if 'd4' in z else 0.;cc=sorted({k//2,(k-1)//2});Y=z['Y'].copy();u=2.**-52;ok=True
if dam=='eps': eps+=.03
if dam=='kappa': kap+=.01
if dam=='ehat': eh-=.001
if dam=='Y': Y[0,0]+=.02
if dam=='X': z['X_2_0_0'][0,0]+=.05
def psd(M,scale):
    """scale: bound for the absolute value of any sum that formed an entry; at most 400 terms per entry"""
    n=len(M); s=(n+2)*u*(abs(np.diag(M)).sum()+n)*1.1+n*400*u*scale
    try: np.linalg.cholesky(M-s*np.eye(n)); return True
    except np.linalg.LinAlgError: return False
R1=np.zeros((4,4)); R1[0,0]=1;R1[3,1]=1;R1[2,2]=-1;R1[1,3]=1; R=np.eye(1)
for _ in range(b): R=np.kron(R,R1)
assert (Y==Y.T).all(); ok&=bool((R@Y@R.T==Y).all()); print('Y symmetric and invariant under the rotation:',ok)
hr,xr,hl,xl=models(*par)
def undoped(N,Ymat=None):
    for p in (0,1):
        for sz in range(0,2*N+1,2):
            q=Sec(N,0,sz,p)
            if q.n==0: continue
            H=(sum(two(q,i,None,xr) for i in range(N))+sum(two(q,i,i+1,xl) for i in range(N-1))).toarray()
            if Ymat is not None:
                for side in (0,1):
                    D=(q.d[:,:b] if side==0 else q.d[:,::-1][:,:b])-5; y=D@(4**np.arange(b)[::-1]); rest=q.key-(D@(q.w[:b] if side==0 else q.w[::-1][:b])); same=rest[:,None]==rest[None,:]; H-=np.where(same,Ymat[np.ix_(y,y)],0)
            yield q,sz,p,(H+H.T)/2
# C1: e <= (E_8 - E_6)/2 <= ehat.  upper bound of E_8 by a trial vector, lower bound of E_6 by Cholesky
q=Sec(8,0,0,0); H=sum(two(q,i,None,xr) for i in range(8))+sum(two(q,i,i+1,xl) for i in range(7)); w,v=sl.eigsh(H,1,which='SA',tol=1e-10); v=v[:,0]; E8=(v@(H@v))/(v@v)+1e-9
E6=min(np.linalg.eigvalsh(H)[0] for _,_,_,H in undoped(6))-1e-7; c1=all(psd(H-E6*np.eye(len(H)),20) for _,_,_,H in undoped(6)) and (E8-E6)/2<=eh; print('C1 (E8-E6)/2 = %.9f <= ehat %.9f'%((E8-E6)/2,eh),c1); ok&=c1
# C2: open pieces of N = k-1 .. 6 rungs (6 = 2n', n'=3 >= b: longer ones by reflection)
for N in range(k-1,7):
    r=True; lo=9
    for q,sz,p,H in undoped(N,Y): r&=psd(H-(kap+N*eh)*np.eye(q.n),20); lo=min(lo,np.linalg.eigvalsh(H)[0]-N*eh) if q.n<500 else lo
    print('C2 N',N,'lowest - N ehat %.7f kappa %.7f'%(lo,kap),r); ok&=r
# C3: windows, every hole number, every spin sector, both parities
worst=None;cnt=0
for nh in range(1,2*k+1):
    r=True;mx=0
    for p in (0,1):
        for sz in range(nh%2,2*k-nh+1,2):
            q=Sec(k,nh,sz,p)
            if q.n==0: continue
            H_=q.d<5;ho=NHR[q.d]
            ex=np.zeros((q.n,k-1));ru=np.zeros((q.n,k));dg=-eh*H_.sum(1)/k
            for i in range(k-1): ex[:,i]=(H_[:,i]|H_[:,i+1])/(k-1)
            for a in range(k):
                for c in range(a+2,k):
                    m=H_[:,a]&H_[:,c]&~H_[:,a+1:c].any(1); N=c-a-1; w=1/(k-1-N); dg[m]-=w*N*eh; ru[m,a+1:c]+=w
                    if N>1: ex[m,a+1:c-1]+=w
            L_=(H_.sum(1)==1)&H_[:,0];R_=(H_.sum(1)==1)&H_[:,-1];dg=dg+kap/2*(L_*1.+R_*1.)
            if nh==1:
                dg-=d1*H_[:,cc].sum(1)/len(cc)
            if nh>=3: dg=dg-d3*nh/k
            dg=dg-(d2*ho[:,cc].mean(1) if nh!=2 else d4*ho[:,cc].mean(1)*far(q.d))
            M=(sum(two(q,i,i+1,hl)/(k-1)+two(q,i,i+1,xl,ex[:,i]) for i in range(k-1))+sum(two(q,i,None,hr)/k+two(q,i,None,xr,ru[:,i]) for i in range(k))+sp.diags(dg-eps*nh/k)).toarray()
            for side in (0,1):
                sg=1-2*side; end=q.d[:,-1] if side==0 else q.d[:,0]
                for rr in range(9):
                    I=np.nonzero(end==rr)[0];h=nh-NHR[rr];nm='%d_%d_%d'%(h,sz-SZR[rr],(p-PR[rr])%2)
                    if h<=0 or not len(I) or 'X_'+nm not in z: continue
                    kk=(q.key[I]-rr)//9 if side==0 else q.key[I]-rr*9**(k-1)
                    assert (kk==z['key_'+nm]).all(); M[np.ix_(I,I)]+=sg*z['X_'+nm]
            for side,E in ((0,L_),(1,R_)):
                I=np.nonzero(E)[0]
                if not len(I): continue
                D=(q.d[I] if side==0 else q.d[I][:,::-1]); W_=q.w if side==0 else q.w[::-1]; yd=D[:,1:b+1]; y=(yd-5)@(4**np.arange(b)[::-1]); rest=q.key[I]-yd@W_[1:b+1]; M[np.ix_(I,I)]+=np.where(rest[:,None]==rest[None,:],Y[np.ix_(y,y)],0)
            assert abs(M-M.T).max()<1e-12; M=(M+M.T)/2; g=psd(M,20); r&=g; cnt+=1; mx=max(mx,q.n); del M; guard()
    print('C3 holes',nh,'largest matrix',mx,'PASS' if r else 'FAIL',flush=True); ok&=r
print('blocks',cnt,'damage',dam or 'none','| k %d b %d t 1 t_rung %g J_leg %g J_rung %g ehat %.8f kappa %.7f d1 %g d3 %g d2 %g d4 %g eps %.7f | peak %.0f'%(k,b,par[1],par[2],par[3],eh,kap,d1,d3,d2,d4,eps,peak())); print('RESULT A','ALL PASSED' if ok else 'REFUSED')
