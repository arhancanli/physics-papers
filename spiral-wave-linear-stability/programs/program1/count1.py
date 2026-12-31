"""PROGRAM 1, counting, last step (31 Dec 2026, joint form of 8.3), in ball arithmetic (python-flint, Arb, 120 bits); written apart from count2.py: Taylor polynomials about the centre of Omega_n, value and derivative at the middle of every piece of the edge plus h^2/2 times a bound of the second derivative (S~, y~; h: half length); |l_i|, |W| by products of |z_c-lam_j|+half length.
Input (npz): no: nodes lam_i, S: s_i (p x p), R: norms of the residuals (columns, with the error of the border rows), YG[i,j]=(<y_i^a,y_j^b>)_ab, G1, G2: Gram matrices of D1=sum w_i y_i, D2=sum w_i K_{lam_i}y_i, w_i=1/prod_{j!=i}(lam_i-lam_j).
Statement proved for every lam0 on the edge: t=CS( |T'| sum_a(sum_i|l_i|R_ia)^2)^(1/2)+|W|(|D1T'|+10.45/.9|D2T'|)+DP|y~T'| )<.95, T'=S~(lam)^{-1}; then S=(1+X)S~ with |X|<=t, and det S, det S~ have the same winding number.
With T=an approximate inverse of S~ at the middle z_c: S~(z)T=1+E(z), |E|<=e on the piece, so |F T'|<=|F T|/(1-e) for F=y~, D1, D2, 1; |F(z)T|<=|F(z_c)T|+h|F'(z_c)T|+h^2/2 sup|F''||T|. The change of arg det S~ on the piece is arg det(1+E) at its ends (principal values, p<=2, e<1).
Binding to omega: S(0) is singular in the exact problem, so sigma_min(S~(0))<1e-3 times the least singular value on the edge is demanded.   usage: count1.py ARRAYS.npz n CS DPOT [pieces a side]"""
import sys, numpy as np
from flint import arb, acb, acb_mat, acb_poly, ctx; ctx.prec=120
def prod(l):
    o=acb(1)
    for x in l: o=o*x
    return o
def run(z,n,CS,DP,P=200):
    no=[complex(x) for x in z["no"]]; m=len(no); S=np.asarray(z["S"]); p=S.shape[1]; R=np.asarray(z["R"],float).reshape(m,p); C=lambda x: acb(float(x.real),float(x.imag)); y0,y1=("-0.3","0.3") if n==0 else ("-0.35","0.3"); x0,x1,y0,y1=arb("-0.1"),arb("0.25"),arb(y0),arb(y1); cen=acb((x0+x1)/2,(y0+y1)/2); H=((x1-x0)**2+(y1-y0)**2).sqrt()/2; H=arb(float(H.upper())*(1+1e-12))
    xi=[(C(x)-cen)/H for x in no]; lagr=[]                      # l_i as polynomials in zeta=(lam-cen)/H, |zeta|<=1 on Omega
    for i in range(m):
        q=acb_poly([1])
        for j in range(m):
            if j!=i: q=q*acb_poly([-xi[j],1])*(1/(xi[i]-xi[j]))
        lagr.append([q[k] for k in range(m)])
    L=acb_mat(lagr)              # L[i,k]
    Sm=acb_mat([[C(S[i,a,b]) for a in range(p) for b in range(p)] for i in range(m)]); A=L.transpose()*Sm                  # Taylor coefficients of S~: m x p^2
    kron=lambda X: acb_mat([[X[i,k] if a==b else acb(0) for k in range(m) for b in range(p)] for i in range(m) for a in range(p)]); LL=kron(L); YG=np.asarray(z["YG"]); Yn=acb_mat([[C(YG[i,j,a,b]) for j in range(m) for b in range(p)] for i in range(m) for a in range(p)]); YT=LL.conjugate().transpose()*Yn*LL
    hi=lambda x: arb(float(x.upper())*(1+1e-14)); mx=lambda x,y: x if float(x.upper())>=float(y.upper()) else y; pos=lambda x: hi(mx(x,arb(0))).sqrt()
    dS=sum((k*(k-1)*hi(sum((abs(A[k,c])**2 for c in range(p*p)),arb(0))).sqrt() for k in range(1,m)),arb(0))/H**2; dY=sum((k*(k-1)*pos(sum((YT[k*p+a,k*p+a].real for a in range(p)),arb(0))) for k in range(1,m)),arb(0))/H**2      # sup|S~''|, sup|y~''| on Omega
    wi=[hi(abs(1/prod([C(no[i])-C(no[j]) for j in range(m) if j!=i]))) for i in range(m)]; G=[acb_mat([[C(np.asarray(z[g])[a,b]) for b in range(p)] for a in range(p)]) for g in ("G1","G2")]
    def lam_max(X):                                             # square root of the largest eigenvalue of the hermitian p x p matrix X, p<=2
        if p==1: return pos(X[0,0].real)
        a,d,b=X[0,0].real,X[1,1].real,abs(X[0,1])+abs(X[1,0]-X[0,1].conjugate()); return pos((a+d+((a-d)**2+4*b*b).sqrt())/2)
    def nr(X): return lam_max(X.conjugate().transpose()*X)
    def powers(zt,N):
        o=[acb(1)]
        for _ in range(N-1): o.append(o[-1]*zt)
        return o
    def Sat(pw): q=acb_mat([pw[:m]])*A; return acb_mat([[q[0,a*p+b] for b in range(p)] for a in range(p)])
    one=acb_mat([[int(a==b) for b in range(p)] for a in range(p)]); det=lambda X: X[0,0] if p==1 else X[0,0]*X[1,1]-X[0,1]*X[1,0]; cor=[acb(x1,y1),acb(x0,y1),acb(x0,y0),acb(x1,y0)]; wind=arb(0); worst=(0.,); emax=0.; cnt=0; tm=0.; CSb,DPb=arb(CS),arb(DP); fl=lambda s: np.array([[complex(float(s[x,y].real.mid()),float(s[x,y].imag.mid())) for y in range(p)] for x in range(p)])
    for a,b in zip(cor,cor[1:]+cor[:1]):
        todo=[(i,1) for i in range(P-1,-1,-1)]; pe=Sat(powers((a-cen)/H,m+1))      # piece (i,q): from i/(Pq) to (i+1)/(Pq); halved until |E|<=.012
        while todo:
            i,q=todo.pop(); h=hi(abs(b-a))/(2*P*q); mid=a+(b-a)*arb(2*i+1)/(2*P*q); pw=powers((mid-cen)/H,m+1); s=Sat(pw); T=acb_mat([[C(v) for v in r] for r in np.linalg.inv(fl(s))]); nT=nr(T); dp=[acb(0)]+[pw[k-1]*k/H for k in range(1,m)]; e=nr(s*T-one)+h*nr(Sat(dp)*T)+h*h/2*dS*nT
            if not e<.012: assert q<1<<20; todo+=[(2*i+1,2*q),(2*i,2*q)]; continue
            V=acb_mat([[pw[k] if u==v else acb(0) for v in range(p)] for k in range(m) for u in range(p)])*T; V1=acb_mat([[dp[k] if u==v else acb(0) for v in range(p)] for k in range(m) for u in range(p)])*T; yT=lam_max(V.conjugate().transpose()*(YT*V))+h*lam_max(V1.conjugate().transpose()*(YT*V1))+h*h/2*dY*nT; ds=[hi(abs(mid-C(x)))+h for x in no]; up=[arb(1)]; dn=[arb(1)]; [up.append(up[-1]*x) for x in ds]; [dn.append(dn[-1]*x) for x in ds[::-1]]; al=[wi[k]*up[k]*dn[m-1-k] for k in range(m)]; Wv=up[m]; cnt+=1
            r=pos(sum((sum((al[k]*arb(float(R[k,c])) for k in range(m)),arb(0))**2 for c in range(p)),arb(0))); TH=T.conjugate().transpose(); g1,g2=[lam_max(TH*g*T) for g in G]; pr=CSb*r*nT/(1-e); pi=CSb*Wv*(g1+arb(1045)/90*g2)/(1-e); pd=CSb*DPb*yT/(1-e); t=float((pr+pi+pd).upper())
            if not t<=worst[0]: worst=(t,complex(float(mid.real.mid()),float(mid.imag.mid())),float(pr.upper()),float(pi.upper()),float(pd.upper()),float(nT.upper()))
            emax=max(emax,float(e.upper())); tm=max(tm,float(nT.upper())); qe=Sat(powers((a+(b-a)*arb(i+1)/(P*q)-cen)/H,m+1)); wind+=det(qe*T).arg()-det(pe*T).arg(); pe=qe
    wind=wind/(2*arb.pi()); sv=np.linalg.svd(fl(Sat(powers(-cen/H,m+1))))[1]
    print("joint bound on the whole edge (Arb, %d pieces): %.4f at lam0=%.4f%+.4fi (parts: residuals %.4f, interpolation %.4f, potentials %.4f; |S~^-1| %.1f); largest |E| %.4f; singular values of S~(0): %s"%(cnt,worst[0],worst[1].real,worst[1].imag,*worst[2:],emax,[float('%.2e'%x) for x in sv]))
    ok=worst[0]<.95 and bool(abs(wind-1)<arb("1e-9")) and sv[-1]*tm<1e-3; return ok,wind,worst[0]
if __name__=="__main__":
    import time; t0=time.time(); z=np.load(sys.argv[1]); n=int(sys.argv[2]); ok,w,t=run(z,n,float(sys.argv[3]),float(sys.argv[4]),int(sys.argv[5]) if len(sys.argv)>5 else 200); print("RESULT count1 n=%d CS=%s DPOT=%s: winding number %s, joint bound %.4f, %.0f s: %s"%(n,sys.argv[3],sys.argv[4],w.str(8),t,time.time()-t0,"PASS" if ok else "FAIL"))
