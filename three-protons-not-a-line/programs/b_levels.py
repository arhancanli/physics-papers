"""Program B, one-electron levels (Section 4 of the paper): number of levels of (1-eps0)T-sum_K 1/r_K (protons on a line) below nu in the sector m, in ball arithmetic of python-flint.
Hydrogenic functions with n<=M on each proton, metric G=T+kappa^2/2, kappa^2=-2 nu/(1-eps0):  sum_K 1/r_K <= F F^* + 3/(kappa(M+1)) G, so
#levels below nu <= #{eigenvalues of D S D > 1-eps0-3/(kappa(M+1))}, D^2=1/(kappa n)-1/(kappa(M+1)).
Overlaps S by Gauss rules (exact for these integrands) in spheroidal coordinates; the count by an approximate eigensystem V,Lam of the midpoint matrix:
A = V Lam V^T + E, |V|^2<=1+|V^T V-1|, so on the space orthogonal to the first j columns of V the form of A is <= max(Lam_{j+1},0)|V|^2+|E|; if that is < threshold there are at most j."""
import numpy as np, functools, sys, math
from flint import arb, arb_mat, fmpz_poly, fmpq, ctx
ctx.prec=160
@functools.lru_cache(None)
def gauss(n):
    """Legendre and Laguerre rules with n points as balls"""
    leg=[arb.legendre_p_root(n,i,weight=True) for i in range(n)]
    # n! L_n(x) has integer coefficients
    f=math.factorial; L=lambda q:fmpz_poly([(-1)**k*math.comb(q,k)*(f(q)//f(k)) for k in range(q+1)]); roots=[r[0].real if hasattr(r[0],"real") else r[0] for r in L(n).complex_roots()]
    assert len(roots)==n and all(bool(x>0) for x in roots); ln1=L(n+1); g=arb(f(n+1))
    lag=[(x,x/((n+1)**2*(ln1(x)/g)**2)) for x in roots]; assert abs(sum(w for _,w in lag)-1)<1e-25 and abs(sum(w for _,w in leg)-2)<1e-25
    return leg,lag
def funcs(M,m,k,r,c,num):
    """angular and radial parts of all chi_nl without exp(-k r); r, c=cos(theta) object or float arrays; without factor sin^m(theta) (put into the weight)"""
    x=2*k*r; P={m:x*0+num(math.prod(range(1,2*m,2)))}      # P_l^m/sin^m, positive sign
    if M>m+1: P[m+1]=(2*m+1)*c*P[m]
    for l in range(m+2,M): P[l]=((2*l-1)*c*P[l-1]-(l+m-1)*P[l-2])/(l-m)
    out=[]; xl=x*0+num(1)
    for _ in range(m): xl=xl*x
    for l in range(m,M):
        a=2*l+1; La=[x*0+num(1),num(1+a)-x]
        for i in range(1,M-l): La.append(((2*i+1+a)*num(1)-x)*La[i]/(i+1)-La[i-1]*(i+a)/(i+1))
        for n in range(l+1,M+1):
            f=math.factorial; q=fmpq(4*f(n-l-1)*(2*l+1)*f(l-m),2*n*f(n+l)*f(l+m)); c2=(num(q) if num is arb else num(float(q.p)/float(q.q))); nn=(c2*k).sqrt() if num is arb else (c2*k)**.5
            out.append((n,l,nn*xl*P[l]*La[n-l-1]))
        xl=xl*x
    return out
def overlap(R,k,M,m,exact):
    leg,lag=gauss(M); num=arb if exact else float; cv=(lambda v:v) if exact else float; a=num(R)/2; q=2*k*a
    xi=np.array([1+cv(x)/q for x,_ in lag for _ in leg],dtype=object if exact else float); et=np.array([cv(y) for _ in lag for y,_ in leg],dtype=object if exact else float); w=np.array([cv(wx)*cv(wy) for _,wx in lag for _,wy in leg],dtype=object if exact else float)
    rA=a*(xi+et); rB=a*(xi-et); cA=(1+xi*et)/(xi+et); cB=(xi*et-1)/(xi-et); e=(-q).exp() if exact else math.exp(-q)
    w=w*(e/q*a*a*k)*(xi+et)                         # volume a^3(xi^2-eta^2), times 1/r_B, times kappa (and n below)
    if m: s2=(a*a*(xi*xi-1)*(1-et*et))/(rA*rB); w=w*(s2 if m==1 else s2**m)
    fa,fb=funcs(M,m,k,rA,cA,num),funcs(M,m,k,rB,cB,num); d=len(fa)
    if not exact: return (np.array([f[2] for f in fa])*w)@np.array([f[2]*f[0] for f in fb]).T,[f[0] for f in fa]
    X=arb_mat(d,len(w),[y for f in fa for y in f[2]*w]); Y=arb_mat(len(w),d,[fb[j][2][i]*fb[j][0] for i in range(len(w)) for j in range(d)]); return X*Y,[f[0] for f in fa]
def matrix(a,b,k,M,m,exact):
    O1,n=overlap(a,k,M,m,exact); O2=O1 if a==b else overlap(b,k,M,m,exact)[0]; O3=overlap(a+b,k,M,m,exact)[0]; d=len(n)
    if not exact:
        q=np.array([(1/(k*x)-1/(k*(M+1)))**.5 for x in n]); I=np.eye(d); S=np.block([[I,O1,O3],[O1.T,I,O2],[O3.T,O2.T,I]]); Q=np.tile(q,3); return S*Q*Q[:,None]
    q=[(1/(k*x)-1/(k*(M+1))).sqrt() for x in n]; N=3*d; A=[[arb(0)]*N for _ in range(N)]
    for i in range(d):
        for c in range(3): A[c*d+i][c*d+i]=q[i]*q[i]
        for j in range(d):
            f=q[i]*q[j]
            for O,r,c in ((O1,0,1),(O2,1,2),(O3,0,2)): A[r*d+i][c*d+j]=A[c*d+j][r*d+i]=O[i,j]*f
    return A
def nu_float(a,b,eps0,M,m,j,lo=-7.,hi=-.15):
    """best nu (floating point) with at most j levels below it"""
    def f(v): k=(-2*v/(1-eps0))**.5; return np.linalg.eigvalsh(matrix(a,b,k,M,m,False))[::-1][j]<1-eps0-3/(k*(M+1))
    for _ in range(24):
        c=(lo+hi)/2; lo,hi=(c,hi) if f(c) else (lo,c)
    return lo
def certify(a,b,eps0,M,m,j,nu):
    """True if proved: at most j levels below nu (a, b, eps0, nu exact doubles)"""
    k=(-2*arb(nu)/(1-arb(eps0))).sqrt(); A=matrix(arb(a),arb(b),k,M,m,True); N=len(A); mid=np.array([[float(x) for x in r] for r in A]); mid=(mid+mid.T)/2; w,V=np.linalg.eigh(mid); w=w[::-1]; V=V[:,::-1]
    toarb=lambda X:arb_mat(X.shape[0],X.shape[1],[arb(float(x)) for x in X.ravel()]); v=toarb(V); vl=toarb(V*1.0)
    VL=arb_mat(N,N,[arb(float(V[i,c]))*arb(float(w[c])) for i in range(N) for c in range(N)]); Am=arb_mat(N,N,[x for r in A for x in r]); E=VL*v.transpose()-Am; T=v.transpose()*v
    fro=lambda X,s:sum(((X[i,c]-(s if i==c else 0))**2 for i in range(N) for c in range(N)),arb(0)).sqrt()
    e,t=fro(E,0),fro(T,1); top=arb(max(float(w[j]),0.)) if j<N else arb(0); assert all(w[i]>=w[i+1] for i in range(N-1))
    thr=1-arb(eps0)-3/(k*(M+1)); ok=bool(top*(1+t)+e<thr); return ok,float(w[j]),float(thr.mid()),float(e.mid())+float(e.rad()),float(t.mid())+float(t.rad())
if __name__=="__main__":
    import time
    t=time.time(); print("float",[(m,j,round(nu_float(1.5,1.5,1e-3,12,m,j),5)) for m,j in ((0,0),(0,1),(0,2),(1,0))],"%.1fs"%(time.time()-t))
    t=time.time(); print("exact",certify(1.5,1.5,1e-3,12,0,1,round(nu_float(1.5,1.5,1e-3,12,0,1)-1e-5,5)),certify(1.5,1.5,1e-3,12,0,1,round(nu_float(1.5,1.5,1e-3,12,0,1)+1e-4,5)),"%.1fs"%(time.time()-t))
