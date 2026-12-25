# exact wave train and far-field coefficients with radii in the algebra l1_nu (arb). omega = ball [om-tau,om+tau]
# G(Q,k)=k^2 Q''+om Q'+f(Q,K Q)=0, phase: Im q_1-type condition fixed by the numerical profile. Then B0 Q_j = -(residual of order j) - 2 k a_j Q'', <Q_num',Q_j>=0
import numpy as np, sys, os, time, pickle
from flint import arb, acb, acb_mat, arb_mat, ctx
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from ubar import Ubar
ctx.prec=128
S=sys.argv[1]; tau=sys.argv[2]; N=int(sys.argv[3]); J=int(sys.argv[4]); nu=arb(sys.argv[5]); out=sys.argv[6]; t0=time.time()
ub=Ubar(S); om0=ub.om; dom=float(sys.argv[7]) if len(sys.argv)>7 else 0.; om0=om0+dom; om=acb(arb(om0)+arb(0,float(tau)),arb(0,float(tau)));   # complex disc of radius tau (tau=0: the point)
A_,B_,E_=arb(4)/5,arb(1)/20,arb(3)/100; I=acb(0,1)
up=lambda x: arb(float(x.abs_upper())*(1+1e-14))     # upper bound as a number
ms=range(-N,N+1); pw=[nu**abs(m) for m in range(0,4*N+2)]
Kf=lambda m: 1/(1-I*om*m)
class P:   # function = trigonometric polynomial (modes |m|<=N, acb balls) + remainder r (norm bound in l1_nu)
    def __init__(s,c,r): s.c=c; s.r=arb(r)
    def nrm(s): return up(sum((c.abs_upper()*pw[abs(m)] for m,c in zip(ms,s.c)),arb(0))+s.r)
    def __add__(s,o): return P([a+b for a,b in zip(s.c,o.c)],s.r+o.r)
    def __sub__(s,o): return P([a-b for a,b in zip(s.c,o.c)],s.r+o.r)
    def scale(s,x): return P([a*x for a in s.c],s.r*up(abs(x)))
    def __mul__(s,o):
        # product through acb_poly
        from flint import acb_poly
        q=(acb_poly(s.c)*acb_poly(o.c)); L=[q[i] for i in range(4*N+1)]; tail=arb(0)
        for i in range(4*N+1):
            m=i-2*N
            if abs(m)>N: tail+=L[i].abs_upper()*pw[abs(m)]
        return P(L[N:3*N+1],up(tail+s.r*o.nrm()+o.r*s.nrm()+s.r*o.r))
    def K(s): return P([c*Kf(m) for m,c in zip(ms,s.c)],s.r)
    def one(): return P([acb(1) if m==0 else acb(0) for m in ms],0)
def zero(): return P([acb(0)]*(2*N+1),0)
# start data
q0=np.zeros(N+1,complex); L=min(N+1,ub.qh.shape[1]); q0[:L]=ub.qh[0][:L]; k=ub.k
def full(c): return [acb(complex(c[-m]).real,-complex(c[-m]).imag) if m<0 else acb(complex(c[m]).real,complex(c[m]).imag) for m in ms]
ref=Ubar(sys.argv[8]) if len(sys.argv)>8 else ub   # the SAME phase condition for all omega: profile of the centre node
qr0=np.zeros(N+1,complex); qr0[:min(N+1,ref.qh.shape[1])]=ref.qh[0][:N+1]
Qn=P(full(qr0),0); Qs=P(full(q0),0); lin=[c.conjugate()*(-I*m) if False else (I*m*c) for m,c in zip(ms,Qn.c)]   # Q_num'
nl=sum((c.abs_upper()**2 for c in lin),arb(0)).sqrt(); lin=[c/arb(float(nl)) for c in lin]
def pair(c): return sum((a.conjugate()*b for a,b in zip(lin,c)),acb(0))
def f_parts(u):
    v=u.K(); o=P.one(); w=u-(v+o.scale(B_)).scale(1/A_); g=u*(o-u); return g*w, (o-u.scale(arb(2)))*w+g, g.scale(-1/A_), v,w,g   # eps*f, eps*f_u, eps*f_v
def mats(k_,fu_,fv_):
    n=2*N+1; M=acb_mat(n+1,n+1)
    for i,m in enumerate(ms):
        for j,l in enumerate(ms):
            d=m-l; z=acb(0)
            if abs(d)<=N: z=fu_.c[d+N]+fv_.c[d+N]*Kf(l)
            M[i,j]=z/E_
        M[i,i]+= -k_*k_*m*m+I*om*m
    return M
# Newton in floating point sense (midpoints) with 128 bits
mid=lambda c: acb(c.real.mid(),c.imag.mid()); kk=arb(k); u=Qs
for it in range(6):
    om_s=om; om=acb(arb(om0)); f,fu_,fv_,v,w,g=f_parts(u); M=mats(kk,fu_,fv_); n=2*N+1
    G=[-kk*kk*m*m*c+I*om*m*c+x/E_ for m,c,x in zip(ms,u.c,f.c)]
    for i,m in enumerate(ms): M[i,n]=-2*kk*m*m*u.c[i]; M[n,i]=lin[i].conjugate()
    M[n,n]=0; rhs=acb_mat([[mid(x)] for x in G]+[[mid(pair([a-b for a,b in zip(u.c,Qn.c)]))]]); M=acb_mat([[mid(M[i,j]) for j in range(n+1)] for i in range(n+1)]); dx=M.solve(rhs); u=P([mid(a-dx[i,0]) for i,a in enumerate(u.c)],0); kk=(kk-dx[n,0].real).mid(); 
    # keep it real
    u=P([mid((u.c[i]+u.c[2*N-i].conjugate())/2) for i in range(2*N+1)],0); om=om_s
    nd=max(float(abs(dx[i,0]).abs_upper()) for i in range(n+1))
    if nd<1e-30: break
print('Newton steps',it+1,'last step %.1e'%nd,'time %.0f'%(time.time()-t0),flush=True)
# ---- radii: A = inverse of the finite block + diagonal tail
n=2*N+1; f,fu_,fv_,v,w,g=f_parts(u); M=mats(kk,fu_,fv_)
for i,m in enumerate(ms): M[i,n]=-2*kk*m*m*u.c[i]; M[n,i]=lin[i].conjugate()
M[n,n]=0; Ai=acb_mat([[mid(M[i,j]) for j in range(n+1)] for i in range(n+1)]).inv(); Ai=acb_mat([[mid(Ai[i,j]) for j in range(n+1)] for i in range(n+1)])
wgt=[pw[abs(m)] for m in ms]+[arb(1)]
def opn(X,r=None): return up(max((sum((X[i,j].abs_upper()*wgt[i] for i in range(X.nrows())),arb(0))/wgt[j] for j in range(X.ncols())),key=lambda z: float(z.abs_upper())))
nA=opn(Ai); lt=lambda m: abs(-kk*kk*m*m+I*om*m); tailA=up(1/lt(N+1)); nAA=up(max(nA,tailA,key=lambda z: float(z)))
def Aop(p,sc=arb(0)):  # A applied to (p, scalar); returns P and scalar, with remainder through the diagonal tail
    b=acb_mat([[c] for c in p.c]+[[acb(sc)]]); y=Ai*b; return P([y[i,0] for i in range(n)],up(p.r*nAA)),y[n,0]
G=[-kk*kk*m*m*c+I*om*m*c+x/E_ for m,c,x in zip(ms,u.c,f.c)]; Gp=P(G,f.r/E_); y,ys=Aop(Gp,pair([a-b for a,b in zip(u.c,Qn.c)])); Y0=up(y.nrm()+abs(ys).abs_upper())
# Z1: I - A DG: finite block + coupling with the tail (coefficients of fu,fv beyond the block)
E1=Ai*M
for i in range(n+1): E1[i,i]-=1
nfu=up((fu_.nrm()+fv_.nrm())/E_)
# columns l with |l|>N : finite output A*(fu_{m-l}), tail output /lt ; columns |l|<=N: tail output
def lost(l):  # norm of column l (|l|<=N) outside the block, divided by weight
    s_=arb(0)
    for d in range(-N,N+1):
        m=l+d
        if abs(m)>N: s_+=(fu_.c[d+N].abs_upper()+fv_.c[d+N].abs_upper()*abs(Kf(l)).abs_upper())*pw[abs(m)]
    return up((s_+fu_.r*pw[abs(l)]+fv_.r*pw[abs(l)])/E_*tailA/pw[abs(l)])
c1=up(max((sum((E1[i,j].abs_upper()*wgt[i] for i in range(n+1)),arb(0))/wgt[j]+(lost(ms[j]) if j<n else arb(0)) for j in range(n+1)),key=lambda z: float(z.abs_upper())))
c2=arb(0)
for l in range(N+1,2*N+1):   # real problem: |l| symmetric
    for sg in(1,-1):
        L_=sg*l; col=[(fu_.c[m-L_+N]+fv_.c[m-L_+N]*Kf(L_))/E_ if abs(m-L_)<=N else acb(0) for m in ms]; y,ys=Aop(P(col,0)); s_=up((y.nrm()+abs(ys).abs_upper())/pw[l]+nfu*tailA+nAA*(fu_.r+fv_.r)/E_); c2=s_ if float(s_)>float(c2) else c2
c2=up(max(c2,arb(up(nfu*nAA*0+nfu*tailA)),key=float)); Z1=up(max(c1,c2,key=float))
nu_=u.nrm(); nu2=up(sum((m*m*c.abs_upper()*pw[abs(m)] for m,c in zip(ms,u.c)),arb(0)))
# second derivative: f_uu etc. as l1 multipliers, plus k-terms 2k d^2 (unbounded: weight through A: |A d^2|)
nAd2=up(max(opn(Ai*acb_mat([[acb(m*m if i==j else 0) for j in range(n+1)] for i,m in enumerate(list(ms)+[0])])),arb((N+1)**2)*tailA,key=float))
Z2=lambda r: up(nAA*((2+6*(nu_+r)+4*(nu_+r)/A_+2*B_/A_+2*(1+2*(nu_+r))/A_)/E_)+nAd2*(4*(abs(kk)+r)+2*(nu_+r))+ nAd2*2*r)
r=arb(float(Y0)*2/(1-float(Z1)) if float(Z1)<1 else 1); ok=bool(Y0+Z1*r+Z2(r)*r*r<r) and bool(Z1+Z2(r)*r<1)
print('N %d nu %s tau %s : |A| %.1f Y0 %.2e Z1 %.4f Z2 %.2e radius %.2e'%(N,sys.argv[5],tau,float(nAA),float(Y0),float(Z1),float(Z2(r)),float(r)),'wave train',ok,'time %.0f'%(time.time()-t0),flush=True)
# ---- component-wise refinement: finite modes as balls, tail |m|>N as a norm in l1_nu
nf=lambda fu_,fv_: up((fu_.nrm()+fv_.nrm())/E_)
def lost_norm(p,fu_,fv_): # norm of the part |m|>N of f_u p+f_v K p for p with finite balls and tail p.r
    x=(fu_*P(p.c,0)+fv_*(P(p.c,0).K())); return up((x.r+(fu_.nrm()+fv_.nrm())*p.r)/E_)
def rb(x): x=float(up(x)); return acb(arb(0,x),arb(0,x))
def tail2fin(T): return [rb(nfu*T/pw[N]) for m in ms]
pad=lambda c,f=1.5,e=1e-36: acb(arb(c.real.mid(),f*float(c.real.rad())+e),arb(c.imag.mid(),f*float(c.imag.rad())+e))
def bmat(k_,uc,fu_,fv_):
    M=mats(k_,fu_,fv_)
    for i,m in enumerate(ms): M[i,n]=-2*k_*m*m*uc[i]; M[n,i]=lin[i].conjugate()
    M[n,n]=0; return M
crad=lambda z: float(z.real.rad())+float(z.imag.rad())
xb=u; G=[-kk*kk*m*m*c+I*om*m*c+x/E_ for m,c,x in zip(ms,u.c,f.c)]; gb=Ai*acb_mat([[g_+rb(f.r/E_/pw[abs(m)])] for m,g_ in zip(ms,G)]+[[pair([a_1-b_1 for a_1,b_1 in zip(u.c,Qn.c)])]])
rr=float(r); X=[c+rb(arb(rr)/pw[abs(m)]) for m,c in zip(ms,u.c)]; kX=acb(kk+arb(0,rr),arb(0,rr) if float(tau)>0 else arb(0)); T=r
for it in range(8):
    fX=f_parts(P(X,T)); MX=bmat(kX,X,fX[1],fX[2]); E1=Ai*MX
    for i in range(n+1): E1[i,i]-=1
    dX=acb_mat([[a_1-b_1] for a_1,b_1 in zip(X,u.c)]+[[acb(kX-kk)]]); y=E1*dX; t=Ai*acb_mat([[z] for z in tail2fin(T)]+[[acb(0)]])
    new=[u.c[i]-gb[i,0]-y[i,0]+t[i,0] for i in range(n)]; kn=(acb(kk)-gb[n,0]-y[n,0]+t[n,0]); kn=kn if float(tau)>0 else acb(kn.real); ff=f_parts(P(X,T))[0]; Tn=up(ff.r/E_*tailA)
    # the true solution lies in the norm ball (inside X) and in new (mean value form): keep the smaller ball of each mode
    X=[z if float(z.real.rad())+float(z.imag.rad())<=float(x_.real.rad())+float(x_.imag.rad()) else x_ for x_,z in zip(X,new)]; kX=kn if crad(kn)<crad(kX) else kX; T=Tn if float(Tn)<float(T) else T
print('refined: k = %s, largest radius of a mode %.1e, tail %.1e'%(kX.real.str(15),max(float(c.real.rad()) for c in X),float(T)),flush=True)
kb=kX; Q=P(X,T); f,fu_,fv_,v,w,g=f_parts(Q); nfu=nf(fu_,fv_); M=bmat(kb,X,fu_,fv_); E1=Ai*M
for i in range(n+1): E1[i,i]-=1
q=[Q]; a=[kb]; T2=up(f.r/E_/abs(kb*kb)); DR=[[T,up(T2/(N+1)),T2]]
def der(i,e): return P([c*(I*m)**e for m,c in zip(ms,q[i].c)],DR[i][e])
def solve(j):
    un=q[:j]+[zero()]; vn=[x.K() for x in un]; o=P.one(); wn=[(un[i]-vn[i].scale(1/A_)-(o.scale(B_/A_) if i==0 else zero())) for i in range(j+1)]; on=[(o if i==0 else zero())-un[i] for i in range(j+1)]
    gn=[]
    for l in range(j+1):
        s_=zero()
        for i in range(l+1): s_=s_+un[i]*on[l-i]
        gn.append(s_)
    R=zero()
    for i in range(j+1): R=R+gn[i]*wn[j-i]
    R=R.scale(1/E_); an=a[:j]+[acb(0)]
    for i in range(j): l=j-i; aa=sum((an[t]*an[l-t] for t in range(l+1)),acb(0)); R=R+der(i,2).scale(aa)
    for i in range(j): R=R+der(j-1-i,1).scale(an[i]*(-2*(j-1-i)-i+1))
    if j>=2: R=R+der(j-2,2)+q[j-2].scale(arb((j-2)*(j-1)-(j-2)))
    bb=acb_mat([[-c+rb(R.r/pw[abs(m)])] for m,c in zip(ms,R.c)]+[[acb(0)]]); y=Ai*bb; Y=[pad(y[i,0],4,1e-34) for i in range(n+1)]; T=arb(float(R.r*tailA)*2+1e-34); good=False
    for it in range(12):
        aj=Y[n]; pj=P(Y[:n],T); rt=up(lost_norm(pj,fu_,fv_)+R.r+2*abs(aj)*abs(kb)*DR[0][2]); Tn=up(rt*tailA)
        z=E1*acb_mat([[c] for c in Y]); t=Ai*acb_mat([[c] for c in tail2fin(T)]+[[acb(0)]]); new=[y[i,0]-z[i,0]+t[i,0] for i in range(n+1)]
        good=all(Y[i].contains(new[i]) for i in range(n+1)) and float(Tn)<=float(T)
        if good: break
        Y=[pad(c,2,1e-34) for c in new]; T=up(Tn*2)
    if not good: raise SystemExit('no inclusion at order %d'%j)
    for it in range(2):
        pj=P(new[:n],Tn); aj=new[n]; rt=up(lost_norm(pj,fu_,fv_)+R.r+2*abs(aj)*abs(kb)*DR[0][2]); Tn=up(rt*tailA); z=E1*acb_mat([[c] for c in new]); t=Ai*acb_mat([[c] for c in tail2fin(Tn)]+[[acb(0)]]); new=[y[i,0]-z[i,0]+t[i,0] for i in range(n+1)]
    T2=up(rt/abs(kb*kb)); q.append(P(new[:n],Tn)); a.append(new[n] if float(tau)>0 else acb(new[n].real)); DR.append([Tn,up(T2/(N+1)),T2]); return R
for j in range(1,J+1):
    solve(j)
    if j in(1,2,3,8,J) : print('  j %d a_j %s |Q_j| %.4g largest radius %.1e tails %.1e %.1e  time %.0f'%(j,a[j].real.str(8),float(q[j].nrm()),max(float(c.real.rad()) for c in q[j].c),float(DR[j][0]),float(DR[j][2]),time.time()-t0),flush=True)
d2=lambda j: sum(m*m*(float(c.real.rad())+float(c.imag.rad())) for m,c in zip(ms,q[j].c))+float(DR[j][2])
print('sum of uncertainties at r=50 (value and second derivative): %.1e'%sum(d2(j)*50.**-j for j in range(J+1)),'time %.0f'%(time.time()-t0))
s40=lambda x: x.mid().str(40,radius=False); hp=dict(as_=[(s40(x.real),crad(x)+1e-37*abs(float(x.real.mid()))) for x in a],qs=[[(s40(c.real),s40(c.imag)) for c in p.c] for p in q],qrs=[[float(c.real.rad())+float(c.imag.rad())+1e-37*float(abs(c).mid()) for c in p.c] for p in q])
pickle.dump(dict(hp=hp,om=om0,ref=(sys.argv[8] if len(sys.argv)>8 else S),khi=kb.real.mid().str(30,radius=False),tau=float(tau),k=(float(kb.real.mid()),crad(kb)+1e-16),a=[(float(x.real.mid()),crad(x)+3e-16*abs(float(x.real.mid()))) for x in a],N=N,nu=float(nu),qc=np.array([[complex(float(c.real.mid()),float(c.imag.mid())) for c in p.c] for p in q]),qr=np.array([[float(c.real.rad())+float(c.imag.rad())+3e-16*float(abs(c).abs_upper()) for c in p.c] for p in q]),DR=[[float(x) for x in z] for z in DR]),open(out,'wb')); print('RESULT series',ok)
