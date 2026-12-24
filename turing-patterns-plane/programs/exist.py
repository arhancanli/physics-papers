#!/usr/bin/env python3
# Existence of a D6-symmetric (hexagonal) stationary solution of
#   0 = Lap u + a - c u - 4 f,  0 = d Lap v + c u - f,  f = u v/(1+u^2)
# on the lattice with |G|^2 = k2*(i^2+j^2+ij), in the space of absolutely convergent Fourier series (l1), by Newton-Kantorovich.
# Ball arithmetic (python-flint).  Input: approximate Fourier coefficients (floats, taken as exact numbers).  usage: exist.py SOL.npz OUT.npz [KN KM]
import sys,numpy as np,time,resource
from flint import arb,arb_poly,arb_mat,fmpq,ctx
ctx.prec=124
a=arb(16);c=arb(3)/5;d=arb(107)/100
def up(x): return float((x if isinstance(x,arb) else arb(x)).abs_upper())*(1+1e-15)
S=512; LAT=0                                 # 0: hexagonal lattice with D6; 1: stripes, modes (i,0) with i -> -i
class F2:                                    # trigonometric polynomial, |i|,|j|<=R, Kronecker packing
    def __init__(s,R,p): s.R=R;s.p=p
    def __mul__(s,o):
        if not isinstance(o,F2): return F2(s.R,s.p*arb(o))
        assert 2*(s.R+o.R)<S; return F2(s.R+o.R,s.p*o.p)
    def lift(s,R): return s.p if R==s.R else s.p*arb_poly([0]*((R-s.R)*(1 if LAT else 1+S))+[1])
    def __add__(s,o):
        R=max(s.R,o.R); return F2(R,s.lift(R)+o.lift(R))
    def __sub__(s,o): return s+o*(-1)
    def co(s): return s.p.coeffs()
    def l1(s): return arb(sum((abs(x) for x in s.co()),arb(0)).abs_upper())
    def table(s,R):                          # coefficients |i|,|j|<=R as dict of arbs and the l1 norm of the rest
        t={}; rest=arb(0)
        for n,x in enumerate(s.co()):
            i=n%S-s.R; j=n//S-(0 if LAT else s.R)
            if abs(i)<=R and abs(j)<=R: t[(i,j)]=x
            else: rest+=abs(x)
        return t,arb(rest.abs_upper())
def const(x): return F2(0,arb_poly([arb(x)]))
def pack(D):
    R=max(max(abs(i),abs(j)) for i,j in D); L=[arb(0)]*(2*R+1 if LAT else (2*R+1)*S)
    for (i,j),x in D.items(): L[(i+R)+(0 if LAT else j+R)*S]=arb(x)
    return F2(R,arb_poly(L))
def gens(x): return [(-x[0],-x[1])] if LAT else [(-x[1],x[0]+x[1]),(x[1],x[0])]
def orbits(K):
    M=[(i,j) for i in range(-2*K,2*K+1) for j in ((0,) if LAT else range(-2*K,2*K+1)) if i*i+j*j+i*j<=K*K]; seen=set(); out=[]
    for m in sorted(M,key=lambda n:(n[0]**2+n[1]**2+n[0]*n[1],n)):
        if m in seen: continue
        o=set(); s=[m]
        while s:
            x=s.pop()
            if x in o: continue
            o.add(x); s+=gens(x)
        seen|=o; out.append(sorted(o))
    return out
def Q(m): return m[0]**2+m[1]**2+m[0]*m[1]
def main(inp,outp,KN=14,KM=40):
    global LAT,S
    t0=time.time(); Z=np.load(inp); LAT=int(Z['lat']) if 'lat' in Z else 0; S=4096 if LAT else 720; k2=arb(fmpq(*[int(x) for x in Z['k2']])); mu,uc,vc,mw,wc=Z['m'],Z['u'],Z['v'],Z['mw'],Z['w']
    # exact symmetrisation: every mode of an orbit carries the coefficient of the listed representative
    def sym(m,x):
        D={}
        for (i,j),y in zip(m.tolist(),x.tolist()):
            s=[(i,j)]
            while s:
                z=s.pop()
                if z in D: continue
                D[z]=y; s+=gens(z)
        return D
    Du,Dv,Dw=sym(mu,uc),sym(mu,vc),sym(mw,wc); u,v,w=pack(Du),pack(Dv),pack(Dw); one=const(1)
    u2=u*u
    wt_,_=(w*(const(2)-(one+u2)*w)).table(w.R); w=pack({m_:arb(x.mid()) for m_,x in wt_.items() if m_ in Dw}); del wt_,Dw     # one Newton step for 1/(1+u^2), truncated
    nu,nv,nw=u.l1(),v.l1(),w.l1(); rho=(one-w*(one+u2)).l1(); assert rho<1
    ew=nw*rho/(1-rho); print('l1 norms u %.4f v %.4f w %.4f rho %.2e'%(up(nu),up(nv),up(nw),up(rho)),flush=True)
    uv=u*v; f=uv*w; ef=uv.l1()*ew; ww=w*w; A=v*(ww*2-w); eA=nv*(4*nw*ew+2*ew*ew+ew); B=u*w; eB=nu*ew
    nA=A.l1()+eA; nB=B.l1()+eB
    lap=lambda D,co: pack({m:-co*k2*Q(m)*arb(x) for m,x in D.items()})
    r1=lap(Du,arb(1))+const(a)-u*c-f*4; r2=lap(Dv,d)+u*c-f; print('residual l1 %.2e %.2e  l1 A %.3f B %.3f errors %.1e %.1e %.1e'%(up(r1.l1()),up(r2.l1()),up(nA),up(nB),up(ef),up(eA),up(eB)),flush=True)
    # finite block
    orb=orbits(KM); nn=sum(1 for o in orb if Q(o[0])<=KN*KN); nm=len(orb); RT=2*KM+2*KN
    tA,_=A.table(RT); tB,_=B.table(RT); z=arb(0)
    def mul(t,rows,cols): return [[sum((t.get((orb[i][0][0]-g[0],orb[i][0][1]-g[1]),z) for g in orb[j]),arb(0)) for j in cols] for i in rows]
    N=range(nn); Tl=range(nn,nm); q=[k2*Q(o[0]) for o in orb]; sz=[len(o) for o in orb]
    MA=mul(tA,N,range(nm)); MB=mul(tB,N,range(nm))
    J=[[(-4*MA[i][j]-((q[i]+c) if i==j else 0)) for j in range(nm)]+[-4*MB[i][j] for j in range(nm)] for i in N]+[[(c if i==j else 0)-MA[i][j] for j in range(nm)]+[-MB[i][j]-(d*q[i] if i==j else 0) for j in range(nm)] for i in N]
    fin=list(N)+[nm+j for j in N]; JN=arb_mat([[row[j] for j in fin] for row in J])
    X=np.linalg.inv(np.array([[float(x.mid()) for x in row] for row in JN.tolist()])); AN=arb_mat([[arb(float(y)) for y in r] for r in X])
    wt=[arb(sz[i]) for i in N]*2
    opA=max(up(sum((abs(AN[i,j])*wt[i] for i in range(2*nn)),arb(0))/wt[j]) for j in range(2*nn)); tail=1/(k2*KN*KN); nAop=max(opA,up(tail))
    P=AN*arb_mat(J); 
    col=[]
    fl=lambda t: {m:up(x) for m,x in t.items()}
    aA=fl(tA); aB=fl(tB)
    # rows outside the block, columns inside: sum over G' outside of |A_{G'-G}|/q'
    KA=2*KM; G=np.array([(i,j) for i in range(-2*KA,2*KA+1) for j in range(-2*KA,2*KA+1)]); 
    Rm=RT; TA=np.zeros((2*Rm+1,2*Rm+1)); TB=TA.copy()
    for (i,j),x in aA.items(): TA[i+Rm,j+Rm]=x
    for (i,j),x in aB.items(): TB[i+Rm,j+Rm]=x
    gi=np.arange(-Rm,Rm+1); GI,GJ=np.meshgrid(gi,gi,indexing='ij'); infl=1+1e-9; k2l=float(k2.lower())*(1-1e-15)
    sA=float((arb(1)*A.l1()).upper()); 
    def outer(m,T):
        a1=GI+m[0]; a2=GJ+m[1]; qq=a1*a1+a2*a2+a1*a2; ma=qq>KN*KN
        return float((T[ma]/(k2l*qq[ma])).sum())*infl
    restA=up(A.table(Rm)[1])/(k2l*KN*KN); restB=up(B.table(Rm)[1])/(k2l*KN*KN)
    c4=up(4+1/d); tA0,tB0=up(nA),up(nB)
    for j in range(2*nm):
        jj=j%nm; s=arb(0)
        for i in range(2*nn): s+=abs((1 if fin[i]==j else 0)-P[i,j])*wt[i]
        s=up(s/sz[jj])
        if jj<nn: s+=c4*((outer(orb[jj][0],TA)+restA) if j<nm else (outer(orb[jj][0],TB)+restB))
        else: s+=((up(c+c/d)+c4*tA0) if j<nm else c4*tB0)/(k2l*KN*KN)
        col.append(s)
    # columns beyond KM
    gap=(KM-KN)**2; bA=sum((abs(x) for m,x in tA.items() if Q(m)>=gap),arb(0))+A.table(Rm)[1]; bB=sum((abs(x) for m,x in tB.items() if Q(m)>=gap),arb(0))+B.table(Rm)[1]
    far=max(nAop*up(5*bA)+(up(c+c/d)+c4*tA0)/(k2l*KM*KM)*0+(up(c+c/d)+c4*tA0)/(k2l*KN*KN), nAop*up(5*bB)+c4*tB0/(k2l*KN*KN))
    Z1=max(max(col),far)+nAop*up(5*(eA+eB)); i=int(np.argmax(col)); print('block orbits %d, |A_N| %.3f, Z1 %.4f (worst column %d of %d: %.4f, beyond %.4f)'%(nn,opA,Z1,i,2*nm,col[i],far),flush=True)
    # Y
    def split(F):
        t,_=F.table(F.R); x=[t.get(orb[i][0],z) for i in N]; out=arb(0)
        for m,y in t.items():
            if Q(m)>KN*KN: out+=abs(y)/(k2*Q(m))
        return x,out
    x1,o1=split(r1); x2,o2=split(r2); y=AN*arb_mat([[t] for t in x1+x2]); Y=up(sum((abs(y[i,0])*wt[i] for i in range(2*nn)),arb(0))+o1+o2/d)+nAop*up(5*ef)
    # second derivatives of f on the ball of radius rs:  f_uu = v u w^2 (2-8w), f_uv = 2w^2-w, f_vv=0
    rs=arb(2)**-20; rh=rho+nw*(2*nu*rs+rs*rs); W=nw/(1-rh); dw=ew+W*nw*(2*nu*rs+rs*rs)/(1)          # |w(U)-wbar| <= |w(U)| |wbar| |u^2-ubar^2| + ew-part
    dw=ew+W*(nw+ew)*(2*nu*rs+rs*rs); U1,V1=nu+rs,nv+rs
    nuv=uv.l1(); del uv,u2,f
    cutto=lambda F,R_: (lambda q_: (pack({m_:x for m_,x in q_[0].items()}),q_[1]))(F.table(min(R_,F.R)))
    wl,el=cutto(w,34); ul,eu=cutto(u,30); vl,ev=cutto(v,30); g3=wl*wl*(const(2)-wl*8)                      # low-order parts, remainders in l1
    fuu=(ul*vl*g3).l1()+(eu*nv+nu*ev)*nw*nw*(2+8*nw)+nuv*(2*nw*el*(2+8*nw)+8*nw*nw*el)+ (U1*rs+V1*rs)*W*W*(2+8*W)+U1*V1*(2*W*dw*(2+8*W)+W*W*8*dw)
    fuv=(ww*2-w).l1()+(4*W+1)*dw
    Z2=nAop*up(5*(fuu+2*fuv))
    print('before: Y %.3e Z1 %.4f Z2 %.3e'%(Y,Z1,Z2),flush=True); disc=(1-Z1)**2-2*Y*Z2; assert disc>0; r=2*Y/((1-Z1)+disc**.5)*(1+1e-6); ok=disc>0 and arb(Y)+arb(Z1)*arb(r)+arb(Z2)*arb(r)**2/2<arb(r) and arb(r)<rs and arb(Z1)+arb(Z2)*arb(r)<1
    print('Y %.3e Z1 %.4f Z2 %.3e radius %.3e'%(Y,Z1,Z2,r),flush=True)
    # errors of the multiplication functions at the true solution, and of the tables written out
    R=arb(r); eAt=eA+(fuu+fuv)*R; eBt=eB+fuv*R
    Rt=int(Z['Rt']) if 'Rt' in Z else 40
    TAf=np.zeros((2*Rt+1,2*Rt+1));TBf=TAf.copy(); 
    for T,F,nm_ in ((TAf,A,'A'),(TBf,B,'B')):
        t,rest=F.table(Rt); e=rest
        for (i,j),x in t.items(): y=float(x.mid()); T[i+Rt,j+Rt]=y; e+=abs(x-arb(y))
        if nm_=='A': eAt+=e
        else: eBt+=e
    # bound of |Lap(U-Ubar)| in l1 from the equation: Lap e_u = c e_u + 4(f(U)-fbar) - r1
    gfu=(A.l1()+eA)+(fuu+fuv)*R; gfv=nB+fuv*R; df=ef+gfu*R+gfv*R; Lu=up(c*R+4*df+r1.l1()); Lv=up((c*R+df+r2.l1())/d)
    np.savez(outp,lat=LAT,A=TAf,B=TBf,eA=up(eAt),eB=up(eBt),r=r,Lu=Lu,Lv=Lv,k2=Z['k2'],m=np.array(list(Du)),u=np.array(list(Du.values())),v=np.array([Dv[x] for x in Du]))
    print('errors of tables A %.2e B %.2e, |Lap error| %.2e %.2e'%(up(eAt),up(eBt),Lu,Lv))
    print('RESULT exist %s radius %.3e time %.0f rss MB %.0f'%('PASS' if ok else 'FAIL',r,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
if __name__=="__main__": main(sys.argv[1],sys.argv[2],*[int(x) for x in sys.argv[3:]])
