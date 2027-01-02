"""Interval arithmetic (python-flint, arb/acb) for ONE ring of four sites, hopping 1, on-site repulsion U.
cert_ring.py pair  : gap, J, Delta_ring, V' for U in [1.98,2.02] (401 points, each valid for |U-Uc| <= 5e-5)
cert_ring.py flux Uc : g_*(U)^2 = inf alpha^2/(2 h^(alpha)), lower and upper bound, valid for |U-Uc| <= 2.5e-5
Method: V = floating-point eigenvectors; B = V* A V and V* V are computed with balls. Ostrowski and Weyl: every eigenvalue of A lies within
(row sums of the off-diagonal part of B) of the sorted diagonal of B, divided by 1 +- |V*V-1|. Nothing is assumed about the quality of V."""
import numpy as np, sys, itertools, resource
from flint import arb, acb, arb_mat, acb_mat, ctx
ctx.prec=100
def basis(k): return [sum(1<<i for i in c) for c in itertools.combinations(range(4),k)]
B={k:basis(k) for k in range(5)}; IX={k:{b:i for i,b in enumerate(B[k])} for k in B}
def sgn(x,i): return (-1)**bin(x&((1<<i)-1)).count('1')
def hopint(k):   # integer matrices of sum_i c_i^* c_{i+1} (sign convention of cells.py), separately for the directed hop
    M=np.zeros((len(B[k]),)*2,int)
    for b in B[k]:
        for j in range(4):
            i=(j-1)%4
            if b>>j&1 and not b>>i&1: c=b^(1<<j); M[IX[k][c|1<<i],IX[k][b]]+=sgn(c,i)*sgn(c,j)
    return M
def parts(a,b):  # H = -(e^{i al/4} F + h.c.) + U D, F, D exact (F integer, 4 D integer)
    F=np.kron(hopint(a),np.eye(len(B[b]),dtype=int))+np.kron(np.eye(len(B[a]),dtype=int),hopint(b))
    D4=np.array([4*bin(x&y).count('1')+4-2*(a+b) for x in B[a] for y in B[b]])
    return F,D4
P={s:parts(*s) for s in ((0,0),(1,0),(1,1),(2,1),(2,2),(3,2))}
def Hf(s,U,al=0.): F,D=P[s]; h=-(np.exp(1j*al/4)*F); h=h+h.conj().T; return h+np.diag(U*D/4)
def spec(s,U,al=None):
    """enclosures of all eigenvalues of the sector s; al None: real matrix at flux 0. U, al arbs (points)."""
    F,D=P[s]; n=len(D)
    if al is None:
        h=Hf(s,float(U)).real; w,V=np.linalg.eigh(h); A=arb_mat(n,n,[-int(x) for x in (F+F.T).ravel()]); M=arb_mat
    else:
        h=Hf(s,float(U),float(al)); w,V=np.linalg.eigh(h); z=(acb(0,1)*al/4).exp(); zc=(acb(0,-1)*al/4).exp()
        A=acb_mat(n,n,[int(x) for x in F.ravel()])*(-z)+acb_mat(n,n,[int(x) for x in F.T.ravel()])*(-zc); M=acb_mat
    for i in range(n): A[i,i]=A[i,i]+U*int(D[i])/4
    if M is arb_mat: Q=arb_mat(n,n,[float(x) for x in V.ravel()]); Qs=Q.transpose()
    else: Q=acb_mat(n,n,[acb(float(x.real),float(x.imag)) for x in V.ravel()]); Qs=acb_mat(n,n,[acb(float(x.real),-float(x.imag)) for x in V.T.ravel()])
    X=Qs*A*Q; S=Qs*Q
    up=lambda m,i:sum((abs(m[i,j]) if j!=i else arb(0) for j in range(n)),arb(0))
    off=max(float(up(X,i).upper()) for i in range(n)); re=(lambda x:x) if M is arb_mat else (lambda x:x.real)
    eps=max(float((up(S,i)+abs(re(S[i,i])-1)).upper()) for i in range(n)); assert eps<1e-10
    d=sorted((re(X[i,i]) for i in range(n)),key=lambda x:float(x.mid())); r=arb(0,off*(1+1e-9)+1e-30); q=1/(1+arb(0,eps*(1+1e-9)))
    return [(x+r)*q for x in d],w,V,A
def lo(x): return float(x.lower())
def hi(x): return float(x.upper())
def op(i,k,dag):  # c_i or c_i^* between k and k-+1 particles of one spin
    k2=k+1 if dag else k-1; M=np.zeros((len(B[k2]),len(B[k])),int)
    for x in B[k]:
        if bool(x>>i&1)!=dag: M[IX[k2][x^(1<<i)],IX[k][x]]=sgn(x,i)
    return M
def pair(Uc,dU):
    U=arb(Uc); E={}; f={}
    for s in P:
        e,w,V,A=spec(s,U); E[s]=e
        if s in((1,1),(2,2)): f[s]=V[:,0]; g2=lo(e[1])-hi(e[0]); E[s,'gap']=g2
    nu=(E[1,1][0]-E[2,2][0])/2; e0=E[2,2][0]; lev={0:E[0,0][0]-4*nu-e0,1:E[1,0][0]-3*nu-e0,3:E[2,1][0]-nu-e0,5:E[3,2][0]+nu-e0}
    # |U-Uc|<=dU: every E changes by <= dU*|sum(n-1/2)(n-1/2)| <= dU, nu by <= dU, levels by <= 2dU+|N-4|dU <= 6 dU
    gap=min([lo(x) for x in lev.values()]+[E[1,1,][0] and E[(1,1),'gap'],E[(2,2),'gap']])-6*dU
    # remaining charges 6,7,8: level(N)=level(8-N)+2 nu (N-4) by the particle-hole map; 2 nu > gap
    assert lo(nu)>gap/2+dU and gap>0
    sec={3:(2,1),1:(1,0),5:(3,2)}
    def vec(M,v,s): return M@v.reshape(len(B[s[0]]),-1)
    fp,fm=f[2,2],f[1,1]
    down=lambda v,s,i,dag:((-1)**s[0]*(v.reshape(len(B[s[0]]),-1)@op(i,s[1],dag).T)).ravel()
    upp=lambda v,s,i,dag:(op(i,s[0],dag)@v.reshape(len(B[s[0]]),-1)).ravel()
    W=[np.array([x(i) for i in range(4)]).T for x in (lambda i:down(fp,(2,2),i,False),lambda i:down(fm,(1,1),i,False),lambda i:upp(fp,(2,2),i,True),lambda i:upp(fm,(1,1),i,True))]
    k={N:Hf(sec[N],Uc).real+np.eye(len(P[sec[N]][1]))*(float(nu.mid())*(N-4)-float(e0.mid())) for N in sec}
    res=[0.]
    def lyap(N,M,Y):  # X with k_N X + X k_M = Y; certified residual bound goes into res
        a,Va=np.linalg.eigh(k[N]); b,Vb=np.linalg.eigh(k[M]); X=Va@((Va.T@Y@Vb)/np.add.outer(a,b))@Vb.T
        am=lambda Z:arb_mat(Z.shape[0],Z.shape[1],[float(x) for x in Z.ravel()])
        R=am(k[N])*am(X)+am(X)*am(k[M])-am(Y); res[0]=max(res[0],hi(sum((R[i,j]**2 for i in range(R.nrows()) for j in range(R.ncols())),arb(0)).sqrt())); return X
    t=lambda Y,X:float((Y*X).sum())
    Yp=W[0]@W[0].T; S1=t(W[3]@W[3].T,lyap(3,3,Yp)) # sum_ij int rho^2, rho=<f-|a_iup e a_jdn|f+>
    def sq(a,Na,b,Nb): return t(a@a.T,lyap(Na,Na,a@a.T))-2*t(a@b.T,lyap(Na,Nb,a@b.T))+t(b@b.T,lyap(Nb,Nb,b@b.T))
    rem=sq(W[0],3,W[1],1); add=sq(W[2],5,W[3],3)
    def cr(a,Na,b,Nb): return t(a@b.T,lyap(Na,Nb,a@b.T))
    cross=cr(W[0],3,W[2],5)-cr(W[0],3,W[3],3)-cr(W[1],1,W[2],5)+cr(W[1],1,W[3],3)
    # errors: residuals of the Lyapunov equations (|Y|_F <= 4, 1/(2 gap)), eigenvectors (see text), rounding of the final sums (1e-9), change of U
    g=gap; ef=1e-9+2*dU/min(E[(1,1),'gap'],E[(2,2),'gap']); dk=1e-9+6*dU
    err=4*res[0]/(2*g)*4+4*(2*ef/(2*g)*2+dk/(4*g*g))+1e-6
    J=4*S1; JD=2*(rem+add); V=-2*2*cross
    return gap,J,4*err,JD,2*4*err*2,V,4*4*err,float(nu.mid()),res[0]
def flux(Uc):
    U=arb(Uc); dU=2.5e-5; E={s:spec(s,U)[0] for s in ((1,1),(2,2),(2,1))}; e0=E[2,2][0]; nu=(E[1,1][0]-e0)/2
    secs={2:(1,1),3:(2,1),4:(2,2)}; g4=lo(E[2,2][1]-E[2,2][0])
    def lev(al): return {N:spec(s,U,arb(al))[0][0]+nu*(N-4)-e0 for N,s in secs.items()}
    # small alpha, N=4: E_4 is even and analytic for |al|<=r, |H(al)-H(0)| <= 8 (e^{r/4}-1) < g4/2, |E_4(al)-E_4(0)| <= M
    r=.03; M=8*(np.exp(r/4)-1)*1.0001; assert M<g4/2
    a=1e-4; c2=(-hi(-lev(a)[4])/a**2); c2=lo(lev(a)[4])/a**2; tail=M*(a/r)**4/(1-(a/r)**2)/a**2; a1=r/40
    k4=-c2+tail+M*a1**2/r**4*1.001      # -level_4 <= k4 al^2 on [0,a1]; levels 2 and 3 are positive there:
    assert lo(lev(0.)[3])-2*a1>0
    # N=2: E_2(al) >= E_2(0): two electrons of opposite spin, positive kernel (diamagnetic inequality)
    C=4*2**.5/16; grid=list(a1*1.01**np.arange(0,int(np.log(np.pi/a1)/np.log(1.01))+2)); best=k4; where=0; ub=(1e9,0)
    prev=None; kl=0
    for x in grid:
        l=lev(x); cur=(x,{N:lo(l[N])-C/2*x*x*(1+1e-14) for N in (3,4)})
        m=max(-hi(l[3]),-hi(l[4]))
        if m>0 and x<=np.pi and x*x/2/m<ub[0]: ub=(x*x/2/m,x)
        if prev:
            for N in (3,4):
                p=(cur[1][N]-prev[1][N])/(x-prev[0]); q=prev[1][N]-p*prev[0]   # -level <= -(q + p al) - C/2 al^2
                c=[prev[0],x]+([-2*q/p] if p and prev[0]<-2*q/p<x else [])
                v=max(-(q+p*y)/y**2-C/2 for y in c)*(1+1e-9)
                if prev[0]<.03: kl=max(kl,v)
                elif v>best: best=v; where=x
        prev=cur
    kU=max(kl+max(10/r**2*dU*2,2*6*dU/.015**2), best+6*dU/.03**2)
    print('U=%.4f: g_*^2 >= %.5f (worst alpha %.4f), <= %.5f (alpha %.4f); -level_4 <= %.4f alpha^2 for alpha<%.5f, K(alpha<.03) %.4f; for |U-Uc|<=2.5e-5: g_*^2 >= %.5f'%(Uc,1/(2*max(best,kl)),where,ub[0],ub[1],k4,a1,kl,1/(2*kU)),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='pair':
        rows=[pair(1.98+.0001*m,5e-5) for m in range(401)]
        g=min(r[0] for r in rows); Jm=min(r[1]-r[2] for r in rows); Dm=max((r[3]+r[4])/(r[1]-r[2]) for r in rows); Vm=min(r[5]-r[6]+r[1]-r[2] for r in rows)
        print('U in [1.98,2.02]: gap >= %.5f, J >= %.3f, Delta_ring <= %.4f (< 2 needed), V\'+J >= %.3f (> 0 needed), largest residual %.1e'%(g,Jm,Dm,Vm,max(r[8] for r in rows)))
        r=pair(2.,0.); print('U=2: gap %.6f J=%.5f+-%.0e Delta_ring=%.6f+-%.0e V\'/J=%.5f nu=%.6f'%(r[0],r[1],r[2],r[3]/r[1],(r[4]+2*r[2])/r[1],r[5]/r[1],r[7]))
    else:
        for u in sys.argv[2:]: flux(float(u))
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
