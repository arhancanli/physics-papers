"""Constants of Section 7, separately written check at lambda = 10^-80 with rounded parameters, plus tests of the analytic lemmas behind the constants.
Decimal arithmetic for the chain, numpy for the tests.   python lambda0_b.py"""
import json, math, os, sys
from decimal import Decimal as Q, getcontext
import numpy as np
getcontext().prec=50; HERE=os.path.dirname(os.path.abspath(__file__)); rng=np.random.default_rng(11); fails=[]
def check(name,left,right):
    ok=left<=right; fails.append(name) if not ok else None; f=lambda v: float(v.log10()) if isinstance(v,Q) else math.log10(v)
    print("  %-58s 10^%8.2f <= 10^%8.2f %s"%(name,f(left),f(right),"ok" if ok else "FAIL"))
# 1. blocks: explicit matrices for three plaquettes and for a bond between two blocks
T=[(.5,.00299,2.3038,.4978,83.3026,82.8012,1.00366,74.184),(1,.00898,1.2863,.4922,27.7304,27.2248,1.00477,24.449),(1.5,.01474,.9319,.4845,16.7410,16.2292,1.00409,14.553),(2,.01853,.7438,.4758,13.0802,12.5606,1.00242,11.223),(2.5,.01966,.6235,.4667,11.9969,11.4684,1.00049,10.205),(3,.01812,.5384,.4577,12.5634,12.0251,.99889,10.663),(3.5,.01424,.4744,.4491,15.3208,14.7723,.99805,13.075),(4,.00847,.4242,.4410,24.5041,23.9449,.99825,21.203),(4.5,.00130,.3838,.4334,150.0973,149.5271,.99964,132.809)]
def pairop(e44,e22,e24,X,i,j,n):                                   # second-order operator of a contact between plaquettes i,j of n
    M=np.zeros((2**n,2**n))
    for s in range(2**n):
        a,b=(s>>i)&1,(s>>j)&1; M[s,s]=-(e24 if a!=b else (e22 if a else e44))
        if a!=b: M[s^(1<<i)^(1<<j),s]-=X
    return M
def conj(phi_,gen,S,nS):
    # e^S(k+Phi)e^-S with [S,k]=-G, G=off-diagonal part of the family gen (norm <= that of gen): orders 6..10 of sum_j ad^j(Phi)/j!+ad^j(G)/(j+1)!, by orders of lambda.
    # phi_: {order:(norm, blocks)}; S: {order: norm}; bound |[S,F]|<=2(n_S+n_F)|S||F| for every pair of orders
    new={}
    for src,extra in ((phi_,0),(gen,1)):
        layer={o:(c,n) for o,(c,n) in src.items()}
        for j in (1,2,3,4):
            nxt={}
            for o,(c,n) in layer.items():
                for q,sv in S.items():
                    if o+q<=10: v,m=nxt.get(o+q,(0.,0)); nxt[o+q]=(v+2*(nS+n)*sv*c,max(m,n+nS-1))
            for o,(c,n) in nxt.items(): v,m=new.get(o,(0.,0)); new[o]=(v+c/math.factorial(j+extra),max(m,n))
            layer=nxt
    return new
def step2(two_block,gap):
    # Step 2 of the reduction up to order 10, two_block = {6: leading, 8: correction}; the first S removes the whole off-diagonal two-block part, the second one that of order 8
    Y=conj(two_block,two_block,{o-4:c/gap for o,(c,n) in two_block.items()},2); F8=Y[8][0]
    Z=conj({6:two_block[6]},{},{4:F8/gap},Y[8][1]); return {10:(Y[10][0]+Z[10][0],0)},F8
chi4=eta2=cross=0
for U,g,e44,e22,e24,X,al,J in T:
    h=pairop(e44,e22,e24,X,0,1,3)+pairop(e44,e22,e24,X,1,2,3); pop=np.array([bin(s).count("1") for s in range(8)]); lev=[np.linalg.eigvalsh(h[np.ix_(pop==m,pop==m)]) for m in range(4)]
    mu=lev[1][0]-lev[2][0]; allv=sorted(np.concatenate([lev[m]+mu*m-(2*lev[1][0]-lev[2][0]) for m in range(4)])); gap=allv[2]; assert abs(allv[0])+abs(allv[1])<1e-9
    a=al+1e-3; bond=pairop(e44,e22,e24,X,0,3,6)+a*a*(pairop(e44,e22,e24,X,1,3,6)+pairop(e44,e22,e24,X,0,4,6)); nb=np.linalg.norm(bond,2); phi=6*nb*1.001
    tb=4*(1+2*a); two=6*tb*tb*(16/(4*g*g)+4*(8*1.1/(2*g))/(2*g))*1.01                 # correction of the two-block term, relative order lambda^2
    fam,F8=step2({6:(phi,2),8:(two,2)},gap); F10=fam[10][0]; chi4=max(chi4,2.01*1.01*F10/J); cross=max(cross,24*two*phi/gap/F10); eta2=max(eta2,1.01*(two+F8)/J)
print("chi <= 10^%.2f lambda^4, eta <= 10^%.2f lambda^2; largest share of the commutators with the correction of the two-block term in order 10: %.4f"%(math.log10(chi4),math.log10(eta2),cross))
# 2. certificate: suprema by sampling, compared with the bounds used in the chain
BOX=json.load(open(HERE+"/boxes_a_all.json"))["d3-half"]; K_,Mmin_,Mmax_,Mk_=148.2,2.249,13.89,None; ks=[]; worst=dict(K=0,Mmin=99,M=0,Mk=0); eta_lo=9; kap_hi=0; rat=0
def MM(w,r,y,nu): G=r*(1-r)+y*r*r; z=1-2*r; return 12*G-6*(1-np.minimum(w,1))*(z*z-4*G*G)+6*z*(z+nu*r+y*r/nu)+6*np.maximum(w-1,0)
for (f1,f2,y1,y2,neg),(sc,e,l,nu) in BOX:
    if f2<=.4999: continue
    for f in np.linspace(max(f1,.4999),f2,9):
        s=f**(2/3) if sc else 1
        for y in np.linspace(y1,y2,9):
            w=np.linspace(0,2,81); M=MM(w,f/2,y,nu); et,ka=e*s,l*s; m9=M[w<=1.0001]; worst["K"]=max(worst["K"],((et-np.linspace(0,1,41)[:41]).clip(0)+1e-4).max()*m9.max()/ka); worst["Mmin"]=min(worst["Mmin"],M.min()); worst["M"]=max(worst["M"],M.max()); worst["Mk"]=max(worst["Mk"],m9.max()/ka); eta_lo=min(eta_lo,et); kap_hi=max(kap_hi,ka); rat=max(rat,math.sqrt((et+1e-4)*m9.max()/ka/6)/et)
print("sampled suprema: K %.1f, M in [%.3f, %.2f], M/kappa %.0f, eta >= %.4f, kappa <= %.4f, sqrt(K/6)/eta <= %.2f"%(worst["K"],worst["Mmin"],worst["M"],worst["Mk"],eta_lo,kap_hi,rat))
KK=max(worst["K"],K_); Mm=20.0; Mn=2.249; Mk=max(worst["Mk"],160)*1.05; eta_lo-=1e-3; kap_hi+=1e-4; rat*=1.03; z=.5001
# 3. parameters (rounded) and constants
D=1.4e-6; eps1=5e-5; Dw=D*.999; w0=eps1*Dw**2/2; n=2e13; l=2*n; m=1e19; N=80; d=.004; th=.0135/d; mst=700
root=math.sqrt; G1=(2/Mn)*root(KK/1.5)/2; Ga0=(1/(4*root(1.5)))*(2*root(KK)/Mn+root(Mk/eps1)/3); G0=2*Ga0/Mn+4*root(KK/6)/Mn**2; b0=2*root(KK/6)/Mn; b1=2.01*b0; GB=G1/w0+G0
print("multiplier: sup |sin|B <= %.2f, |grad B| <= %.2f/W+%.0f"%(b1,G1,G0))
E1,E2=4.73/n,22.3/n**2; cc=12*root(KK/6); rt3=root(3.01)
check("kernel: correction smaller than the reserve",max(((4*G1/(t*t)+G0)*E1+2*GB*E2/t)*t*(cc+4*z*t) for t in np.geomspace(Dw,rt3,400))*1.05,eps1/kap_hi)
slack=.0102*.24995*.75005
check("cost of the reserve",eps1*rat*.911,.36*slack)
# shells, own optimisation on a grid of d
xh=.51; Dk=128*4.01**2; A1=6.01*Dk*2.61**3/16/xh**2; A3=1/8; A4=8*2.62**3; gn=8*.694**3*.333*.999/64/36
cs2=max(min((2*xh/(gn*.84))*(A1/zz+2*Dk/8/16/xh**2*1e-10+A3*zz) for zz in np.geomspace(10,1e5,2000)) for _ in (0,))*1.02
check("sum of the shells above 0.1 lambda (part linear in d)",root(cs2)*D,.56*slack)
et=Q(3)*Q(chi4)*Q(10)**(-4*N); last=Q(5)*Q(root(2.05*2*xh/(gn*.84)*2*root(A3*A4)))*et.sqrt().sqrt()/(Q(10)**(-N)/10).sqrt(); check("sum of the shells (part with the additive error)",last,Q(.001*slack))
check("corners",3*36*(2*D)**1.5,.06*slack)
# window errors
P1,P2=10.95/m,119.5/m**2; Bm=b0/root(w0); Lh=.5*((Mm+6)*Bm**1.5+1.5*Mm*root(rt3*b1)*GB); tol=.045*slack*eta_lo*4/kap_hi/2
F=lambda t: .5*(np.sqrt(b1*t)*((Mm+9)*(2*b1/t)**1.5+1.5*Mm*np.sqrt(1.5*b1*t)*(16.1*G1/t**2+G0))); ts=np.geomspace(root(w0),rt3,3000); F2=F(ts).max()*1.02
dbet=(2*b1/ts+1.5*ts*(16.1*G1/ts**2+G0)).max()*1.02; dglob=2*(Bm+rt3*GB)/root(w0)
gl=2/root(w0)+.58/eps1+4*rt3/Mn; rho=math.log(33.9)/gl
errs=[48*(F2*P1+2*root(b1)*w0**-.25*Lh*P2),6*z*(2*b1*P1+2*(dbet*P1+dglob*P2)),4.5*(4*b1**2*rt3*P1+2*Mm*b1*(dbet*P1+dglob*P2)),12*b1*64*m**-5*(math.pi*root(3)/rho)**8]; check("smearing by the window",sum(errs),tol)
# measurement strength
S=Q(4*m+2*l+20); Y=Q(m)**3/64; B1=Q(2*l+3)**Q("1.5")*Q(b1); x=Q(m)**3*B1; s=Q(10)**-134; Dt=Q("6.01")*128*B1**2*(S+1)**3; t3=Q(tol)/4
check("strength: |sX| <= 1/4",s*x,Q("0.25")); check("cubic terms of the measurement",3*Q("2.1")*s*x*Dt/Y,t3)
e=Q(th)**(-mst)/Q(d); chi=Q(chi4)*Q(10)**(-4*N); check("additive error of the twist bound + 2 chi",3*8*S**3/Y*(e+2*chi)/s**2,t3); check("commutators in an almost-ground state",1200*S**6*B1**2/Y*chi.sqrt(),t3)
# twist bound
w=2*d*th*math.exp(26.6*d); check("tree sum: 6 w exp(1) <= 1/2",6*w*math.e*1.0001,.5)
R=Q(mst)/Q(d); eta=Q(eta2)*Q(10)**(-2*N); points=12*Q(mst)**3; ghi,glo=Q(10)**-40,Q(10)**-110
kap=points*3*mst*ghi*R+points*mst*11*2*eta*(R**9+R**2/glo); check("Kotecky-Preiss",kap,1/Q(44*mst)); check("loss coefficient",3*8*S**3/Y*275*kap/Q(d),t3)
# 4. tests of lemmas
bad=0
for _ in range(200000):
    sp,sq=rng.uniform(-1,1,2); Bp=10**rng.uniform(-3,3); Bq=Bp*33.9**rng.uniform(-1,1); same=sp*sq>0
    if same: Bq=10**rng.uniform(-3,3)
    if (sp*Bp+sq*Bq)*(sp+sq)<4*sp*sq*math.sqrt(Bp*Bq)-1e-9*(Bp+Bq): bad+=1
print("  kernel inequality (sp Bp + sq Bq)(sp+sq) >= 4 sp sq sqrt(Bp Bq): violations %d of 200000"%bad); fails+=["kernel inequality"]*int(bad>0)
for nn in (5,20,200):
    q=np.linspace(-math.pi,math.pi,400001)[:-1]+1e-9; k=(np.sin(nn*q/2)/np.sin(q/2))**4; e2=(k*4*np.sin(q/2)**2).sum()/k.sum(); assert abs(e2-6/(2*nn*nn+1))<1e-6; assert (k*q*q).sum()/k.sum()<=7.41/nn**2
print("  Jackson kernel: second moment 6/(2n^2+1) confirmed")
f,y,(sc,e_,l_,nu)=.76,.6,(False,.5157,.06032,.9559); r=f/2; viol=0; mxr=0                # gradient bound on random points, one box
def a2(p):
    w=(np.sin(p)**2).sum(-1); om=1-np.cos(p).sum(-1)/3; W=w+w0t; return (-(1-f)+np.sqrt((1-f)**2+1.5*((e_-om).clip(0)+eps1)*MM(om,r,y,nu)/(l_*W)))/3, MM(om,r,y,nu), W
w0t=1e-6
for scale in (1e-3,1e-2,.1,1,3):
    p=rng.uniform(-1,1,(40000,3))*scale+math.pi*rng.integers(0,2,(40000,3)); dp=rng.normal(size=(40000,3)); dp*=1e-7/np.linalg.norm(dp,axis=1)[:,None]
    a_,M_,W_=a2(p); c_,Mc,_=a2(p+dp); gr=abs(2*c_/Mc-2*a_/M_)/1e-7; mxr=max(mxr,(gr/(G1/W_+G0)).max())
print("  gradient of the multiplier / bound: at most %.3f"%mxr); fails+=["gradient"]*int(mxr>1)
L=4; X3=np.array(np.meshgrid(*[range(L)]*3,indexing="ij")).reshape(3,-1).T; ph=2*math.pi*X3/L; a=rng.random(64); neg=[int(np.where((X3==(-x)%L).all(1))[0][0]) for x in X3]; a=(a+a[neg])/2; c=a+.3
G=np.real(np.exp(1j*(X3@ph.T))@np.diag(a)@np.exp(-1j*(X3@ph.T)).T)/64; C=np.real(np.exp(1j*(X3@ph.T))@np.diag(c)@np.exp(-1j*(X3@ph.T)).T)/64
v=rng.random(64); sh=[int(np.where((X3==(x+[1,0,0])%L).all(1))[0][0]) for x in X3]; u=np.zeros((64,64),complex); u[range(64),sh]+=-1j*v; u[sh,range(64)]+=1j*v; dist=((X3[:,None]-X3[None]+2)%4-2); gk=np.prod(np.array([1,.5,0,.5])[dist%4]/2,axis=2); xi=gk@u@gk
pos=np.real(np.einsum("xy,XY,xX,yY",xi,u.conj(),G,C,optimize=True)+np.einsum("xy,XY,xX,yY",xi.conj(),u,C,G,optimize=True))
F=np.exp(1j*X3@ph.T); Gp=np.real(gk[0]@F); vh=lambda s: (v[:,None]*np.exp(1j*X3@s.T)).sum(0); mom=0
for i in range(64): qq=ph; mom+=((a[i]*c+c[i]*a)*Gp[i]*Gp*4*np.sin((ph[i,0]+qq[:,0])/2)**2*abs(vh(ph[i]-qq))**2).sum()/64**2
print("  gain formula of the shells: position space %.9f, momentum space %.9f"%(pos,mom)); fails+=["gain formula"]*int(abs(pos-mom)>1e-8)
nS=3; Sp=np.array([[0,1],[0,0]]); at=lambda i: np.kron(np.kron(np.eye(2**i),Sp),np.eye(2**(2*nS-1-i))); sp=[at(i) for i in range(2*nS)]; mx=0
for _ in range(60):
    xi=rng.normal(size=(nS,nS)); xi*=np.sign(rng.random((nS,nS))-.3*rng.random()); Bx=max(abs(xi).sum(0).max(),abs(xi).sum(1).max()); X=sum(xi[i,j]*sp[i]@sp[nS+j].T for i in range(nS) for j in range(nS)); X=X+X.T; k=sp[0]@sp[1].T; k=k+k.T; c1=X@k-k@X; mx=max(mx,np.linalg.norm(X@c1-c1@X,2)/Bx**2)
print("  |[X,[X,k]]|/B^2 at most %.2f in 60 random cases (bound 128)"%mx); fails+=["double commutator"]*int(mx>128)
print("RESULT lambda0_b","OK" if not fails else "FAIL "+str(fails))
sys.exit(1 if fails else 0)
