# Program 2 (own derivation, no code shared with program 1).  Down spins are replaced by holes at the mirror site: h_{sx} = c*_{x down}.  Then with m = n - 1/2
#   k = -sum T (c*c + h*h) - U sum_x m_x(up) m_{sx}(h) ,   N = 7 + n_up - n_h .   Exchange of the two species is an exact symmetry (= particle-hole symmetry).
# f- lives in (3,4), f+ = its transpose in (4,3); the states between them in (4,4) = symmetric + antisymmetric matrices; two electrons less: (3,5).
# Levels: successful floating Cholesky factorisation => B >= -g tr B, g = (N+2)u/(1-(N+2)u).  J_0, Delta: ball arithmetic (Arb).
import sys, json, time, resource
from itertools import combinations
import numpy as np
from flint import arb, arb_mat, ctx
ctx.prec=80; t0=time.time(); P=json.load(open(sys.argv[1])); CTRL=sys.argv[2] if len(sys.argv)>2 else ''
# controls that must end with FAIL: double (wrong symmetric block), U (0.9 U), contact (Delta > 1)
if CTRL=='U': P['U']=P['U']*9//10
if CTRL=='contact': P['v']=P['v_control']
def fail(why): print('RESULT program 2 FAIL:',why); sys.exit(1)
def need(ok,why):
    if not bool(ok): fail(why)
q=P['den']; U=P['U']      # all energies in units 1/q ; interaction U m m' has quarters: multiply everything by 4
n=7; mir=[0,4,5,6,1,2,3]; X=P['x']; bond={}
for j in range(3): bond[0,1+j]=X[j]; bond[1+j,1+j]=X[3+j]
bond[1,2],bond[1,5],bond[1,3],bond[1,6],bond[2,3],bond[2,6]=X[6:12]
Tm=[[0]*n for _ in range(n)]
for (a,b),z in bond.items():
    for (c,d,s) in ((a,b,1),(b,a,1),(mir[a],mir[b],-1),(mir[b],mir[a],-1)):
        assert Tm[c][d] in (0,s*z); Tm[c][d]=s*z
S4=4*q       # H_int = 4 q k is an integer matrix
def guard():
    if resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>float(P.get('mem',2.95e8 if sys.platform=='darwin' else 1e12)): print('STOP: memory limit',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); sys.exit(3)
def kin(r):
    B=[c for c in combinations(range(n),r)]; pos={c:i for i,c in enumerate(B)}; K=[[0]*len(B) for _ in B]
    for j,c in enumerate(B):
        for i,y in enumerate(c):
            rest=c[:i]+c[i+1:]
            for w in range(n):
                if w in rest or Tm[w][y]==0: continue
                k=sum(z<w for z in rest); K[pos[rest[:k]+(w,)+rest[k:]]][j]-=4*Tm[w][y]*(-1)**(i+k)
    return B,np.array(K,dtype=np.int64)
KIN={r:kin(r) for r in range(n+1)}
def ham(r,s):
    B1,K1=KIN[r]; B2,K2=KIN[s]; a,b=len(B1),len(B2); O1=np.array([[2*(y in c)-1 for y in range(n)] for c in B1]); O2=np.array([[2*(mir[y] in c)-1 for y in range(n)] for c in B2])
    H=np.kron(K1,np.eye(b,dtype=np.int64))+np.kron(np.eye(a,dtype=np.int64),K2); i=np.arange(a*b); H[i,i]-=(U*(O1@O2.T)).ravel(); return H
def above(H,sig,defl=None):
    # proves H - sig > -margin (units 1/S4) for dyadic sig (exact doubles) ; with defl = (tau,f): H + tau f f^T
    B=(H-0).astype(float); N=len(B); B[np.arange(N),np.arange(N)]-=sig; extra=0.
    if defl: tau,f=defl; F=tau*np.outer(f,f); extra=4*2.**-53*(abs(F).sum(1).max()+abs(B).sum(1).max()); B=B+F
    try: L=np.linalg.cholesky((B+B.T)/2)
    except np.linalg.LinAlgError: fail('a level lies below E0 + gap_target (Cholesky)')
    need(np.isfinite(L).all(),'Cholesky not finite'); g=(N+2)*2.**-53; return 1.01*g/(1-g)*abs(np.diagonal(B)).sum()+extra
# ---- ground vector in (3,4)
H=ham(3,4); assert (H==H.T).all(); w,V=np.linalg.eigh(H.astype(float)/S4); f=V[:,0].copy(); del V
F=arb_mat(1225,1,[arb(float(z)) for z in f]); HF=[]; 
for i in range(1225):
    nz=np.nonzero(H[i])[0]; HF.append(sum((int(H[i,j])*F[int(j),0] for j in nz),arb(0)))
nn=sum((F[i,0]*F[i,0] for i in range(1225)),arb(0)); e=sum((F[i,0]*HF[i] for i in range(1225)),arb(0))/nn     # Rayleigh quotient, units 1/S4
res=(sum(((HF[i]-e*F[i,0])**2 for i in range(1225)),arb(0))/nn).sqrt(); ee=float(e.mid()); up=lambda z:float(z.upper()); GT=P['gap_target']
sig=float(np.floor((ee+GT*S4)*1024)/1024); m0=above(H,sig,(4.*S4,f)); lam2=sig-m0       # second eigenvalue >= lam2 (one-dimensional deflation)
d=lam2-up(e); r=up(res); E_lo=ee-r*r/d-1e-9; guard(); print('E0 in [%.12f, %.12f], second level of the sector >= E0 + %.6f'%(E_lo/S4,up(e)/S4,d/S4)); ef=1.5*r/d; print('error of the ground vector <= %.1e'%ef)
gap=d/S4; need(np.isfinite([ef,d,r,E_lo]).all() and d>0 and ef<1e-6,'ground vector')
for a,b in ((0,0),(1,0),(1,1),(2,1),(2,2),(3,2),(4,3)):
    A=ham(a,n-b); m=above(A,sig); gap=min(gap,(sig-m-up(e))/S4); assert (A==A.T).all()
guard(); print('all other sectors with N <= 7 lie above E0 + %.6f (N > 7: exact symmetry)  %.0f s'%(gap,time.time()-t0),flush=True)
# ---- total spin: S^+ of the original electrons on (3,3): sum c*_{x up} c_{x down} = sum c*_x h*_{sx}
def cre(r,x):
    B1=KIN[r][0]; pos={c:i for i,c in enumerate(KIN[r+1][0])}; M=np.zeros((len(pos),len(B1)),dtype=np.int64)
    for j,c in enumerate(B1):
        if x not in c: k=sum(z<x for z in c); M[pos[c[:k]+(x,)+c[k:]],j]=(-1)**k
    return M
f2=f.reshape(35,35); Sp=sum(cre(3,x)@f2@cre(4,mir[x]).T for x in range(n)); assert (Sp**2).sum()**.5+7*ef+1e-10<1.4; print('S = 0: |S^+ f| <= %.1e'%((Sp**2).sum()**.5+7*ef+1e-10))
# ---- pair functions
v=P['v']; vd=P['vden']; assert all(v[mir[i]]==v[i] for i in range(n)); nv=float((arb(sum(z*z for z in v)).sqrt()/vd).upper())
C3=sum(v[x]*cre(3,x) for x in range(n)); C4=sum(v[x]*cre(4,x) for x in range(n)); G2=arb_mat(35,35,[arb(float(z)) for z in f])
u=arb_mat([[arb(int(z)) for z in r] for r in C3])*G2                      # (4,4)
mv=G2*arb_mat([[arb(int(z)) for z in r] for r in C4.T])                   # (3,5): f C4^T
def spec(N,row,Mf,vec):
    # matrix with exact entries row(i) = list of (k, arb), floating copy Mf ; spectral data with ball bounds, little memory: products by rows and by blocks of columns
    need(abs(Mf-Mf.T).max()<=1e-12*abs(Mf).max(),'matrix of a block is not symmetric') if CTRL!='double' else None
    w,V=np.linalg.eigh((Mf+Mf.T)/2); s=arb(0); t=arb(0); nm=float(abs(Mf).sum(1).max())+float(abs(w).max()); guard()
    for i in range(N):
        r=row(i); R=arb_mat(1,len(r),[z for _,z in r])*arb_mat(len(r),N,[arb(float(z)) for k,_ in r for z in V[k]])
        for j in range(N): s+=(R[0,j]-arb(float(V[i,j]))*arb(float(w[j])))**2
    VT=arb_mat(N,N,[arb(float(z)) for z in V.T.ravel()]); c=VT*arb_mat(N,1,vec); guard(); st=60
    for a in range(0,N,st):
        b=min(N,a+st); O=VT*arb_mat(N,b-a,[arb(float(z)) for z in V[:,a:b].ravel()])
        for i in range(N):
            for j in range(a,b): t+=(O[i,j-a]-(1 if i==j else 0))**2
    rho=up(s.sqrt()); dl=up(t.sqrt()); guard(); return w,[c[j,0] for j in range(N)],1.001*(rho+dl*(nm+rho)),dl
def block(M,vec): return spec(len(M),lambda i:[(int(k),arb(int(M[i,k]))) for k in np.nonzero(M[i])[0]],M.astype(float),vec)
A=ham(4,4); I=np.arange(1225).reshape(35,35); iu=[(i,j) for i in range(35) for j in range(i,35)]; ia=[(i,j) for i in range(35) for j in range(i+1,35)]; rt=arb(2).sqrt()
assert (A==A[np.ix_(I.T.ravel(),I.T.ravel())]).all()
# symmetric block: basis e_ij = (|ij>+|ji>)/sqrt2 (i<j), |ii>.  To stay with integers use the similar matrix in the non-normalised basis only for i<j; factors sqrt2 are avoided by splitting.
a1=np.array([I[i,j] for i,j in iu]); a2=np.array([I[j,i] for i,j in iu]); off=np.array([i!=j for i,j in iu])
Ms=A[np.ix_(a1,a1)]+A[np.ix_(a1,a2)]; assert (Ms[:,~off]%2==0).all()
if CTRL!='double': Ms[:,~off]//=2      # for i=j the vectors |ij>, |ji> are the same one and must be counted once (error of the first version; kept as a control)
b1=np.array([I[i,j] for i,j in ia]); b2=np.array([I[j,i] for i,j in ia]); Ma=A[np.ix_(b1,b1)]-A[np.ix_(b1,b2)]
# Ms acts on coefficients x_ij (i<=j) of the symmetric matrix; symmetric after scaling with sqrt2 on i<j.  Entries (diag, off): need sqrt2: kept as balls.
def blockS(M,vec):
    N=len(M); sc=[rt if o else arb(1) for o in off]; sf=np.array([2**.5 if o else 1. for o in off]); return spec(N,lambda i:[(int(k),arb(int(M[i,k]))*sc[i]/sc[int(k)]) for k in np.nonzero(M[i])[0]],M*sf[:,None]/sf[None,:],vec)
us=[(u[i,j]+u[j,i])/rt if i!=j else u[i,i] for i,j in iu]; ua=[(u[i,j]-u[j,i])/rt for i,j in ia]
del A,I,H; ws,cs,es,ds=blockS(Ms,us); del Ms; wa,ca,ea,da=block(Ma,ua); del Ma; w5,c5,e5,d5=block(ham(3,5),[mv[i,j] for i in range(35) for j in range(21)]); print('spectral errors %.1e %.1e %.1e (units 1/%d)  %.0f s'%(es,ea,e5,S4,time.time()-t0))
den=arb(vd)**2; lst=lambda c,sg:[(sg*z*z/den) for z in c]
ap=[(float(w)-ee,z) for w,z in zip(ws,lst(cs,1))]; am=[(float(w)-ee,z) for w,z in zip(wa,lst(ca,1))]; rem=[(float(w)-ee,z) for w,z in zip(w5,lst(c5,1))]
E7=max(es,ea)+r; E5=e5+r; g7=min(gap*S4,ap[0][0],am[0][0]); g5=min(gap*S4,rem[0][0])
def J2(a,b):
    M2=arb_mat(len(b),1,[y for _,y in b]); t=arb(0)
    for x,y in a: t+=y*(arb_mat(1,len(b),[1/(arb(x)+arb(z)) for z,_ in b])*M2)[0,0]
    return t
SS,SA,AA=J2(ap,ap),J2(ap,am),J2(am,am); SM,AM,MM=J2(ap,rem),J2(am,rem),J2(rem,rem)
eu=nv*(ef+max(ds,da))+nv*1e-15; em=nv*(ef+d5)+nv*1e-15
def er(e1,ga,x1,e2,gb,x2): z=ga+gb; return 1.01*nv**2*((nv*2*e1/z+nv**2*x1/z**2)+(nv*2*e2/z+nv**2*x2/z**2))
err=er(eu,g7,E7,eu,g7,E7); e1=er(eu,g7,E7,em,g5,E5); e2=er(em,g5,E5,em,g5,E5)
b=lambda x:arb(0,x); J0=4*S4*(SS-2*SA+AA+b(err)); X_=4*S4*(SS+2*SA+AA-2*SM-2*AM+MM+b(err+2*e1+e2)); D=X_/J0
Jl,Ju,Dl,Du=float(J0.lower()),float(J0.upper()),float(D.lower()),float(D.upper()); print('J_0 in [%.8f, %.8f], Delta in [%.8f, %.8f]'%(Jl,Ju,Dl,Du))
need(np.isfinite([gap,Jl,Ju,Dl,Du,es,ea,e5,err,e1,e2]).all(),'a number is not finite'); need(max(es,ea,e5)<1e-4,'spectral error too large'); need(gap>0,'gap'); need(Jl>0,'J_0 > 0 not proved'); need(Dl>-1e-6 and Du<1,'Delta < 1 not proved'); need((Ju-Jl)<1e-2*Jl,'enclosure of J_0 too wide')
rd=lambda z,k,up: (np.ceil if up else np.floor)(z*10.**k)/10.**k      # bounds rounded to the safe side
print('RESULT program 2 OK gap >= %.5f Delta <= %.6f J_0 >= %.6f  %.0f s MB %.0f'%(rd(gap,5,0),rd(Du,6,1),rd(Jl,6,0),time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
