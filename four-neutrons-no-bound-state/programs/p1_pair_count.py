# Program 1, pair inequality, part 1: number of negative directions (ball arithmetic, python-flint). For every partial wave: V + eps k^2 + sum_t |g_t><g_t| >= 0
# (1) strength functions (decimals) read from strength.json; (2) phi_t = piecewise quintic C^2 functions, H phi_t = g_t + eta_t, N_ts = -<phi_t,H phi_s>;
# (3) number of negative directions of H=V+eps_h k^2 at most n through an explicit Riccati function with n jumps; (4) all other waves: J=4,6 Riccati without jump, the rest pointwise.
import sys, json, os, time, resource, numpy as np
from flint import arb, acb, arb_series, ctx, fmpq, arb_mat
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import p1_force as A8
ctx.prec=80; Q=lambda s: arb(s)
HC=arb('197.32705'); MP0=arb('134.9739'); MPC=arb('139.5675'); MN=arb('939.56563'); HMb=HC*HC/MN; CC=arb('2.1'); R0=arb('0.5'); AA=arb('0.2'); F2=arb('0.075')
MU0=MP0/HC; MU=(MP0+2*MPC)/3/HC; OPE=F2*(MP0/MPC)**2*MP0/3
PAR={(0,'c'):('-11.27028','3342.7664','1857.4367','0'),(0,'l2'):('0.12472','16.7780','9.0972','0'),(1,'c'):('-7.62701','1811.5710','967.2603','1847.8059'),(1,'l2'):('0.06709','342.0669','185.4713','-615.2339'),
 (1,'t'):('1.07985','0','-190.0949','-811.2040'),(1,'ls'):('-0.62697','-570.5571','-309.3605','819.1222'),(1,'ls2'):('0.74129','9.3418','5.0652','-376.4384')}
PAR={k:[arb(x) for x in v] for k,v in PAR.items()}
MAG=os.environ.get('MAG','1')=='1' # magnetic moment term of the source, V_MM(nn) = -alpha mu_n^2/(4 M_n^2) [ (2/3) F_delta sigma.sigma + F_t/r^3 S12 ], b=4.27 fm^-1; MAG=0: strong part only
BB=arb('4.27'); KM=-HC*arb('1.91304')**2/(4*MN*arb('137.03599')) # in fm (divided by hbar^2/M_n)
def up_abs(x): return float(abs(x[0] if isinstance(x,arb_series) else x).upper()) if not isinstance(x,acb) else float(abs(x).upper())
def mag(r):
    """coefficients of sigma.sigma and S12 (over hbar^2/M_n)"""
    x=BB*r; e=(-x).exp(); d=BB**3*(3+3*x+x*x)*e/48
    if up_abs(x)<=2.5: # F_t/x^3 = e^-x ( x^2/720 + sum_{n>=6} x^(n-3)/n! )
        t=arb(0); f=arb(1)
        for n in range(1,46):
            f=f*n
            if n>=6: t=t+x**(n-3)/f
        t=(x*x/720+t+rem(x))*e*BB**3
    else: t=(1-(1+x+x*x/2+x*x*x/6+x**4/24+x**5/144)*e)/(r*r*r)
    return KM*2*d/3,KM*t
def rem(x): # remainder n>=46 of the series, |x|<=2.5: value and first derivative below 1e-35
    z=arb(0,1e-30)
    return arb_series([z,z]) if isinstance(x,arb_series) else acb(z,z) if isinstance(x,acb) else z
def mag0(ball): # balls [0,r1]: 0<=F_t/r^3<=b^3 x^2/720
    x=BB*ball; d=BB**3*(3+3*x+x*x)*(-x).exp()/48; m=BB**5*ball*ball/1440; return KM*2*d/3,KM*arb(0,1)*m.upper()+KM*m.upper()
def radials(S,r):
    """dict of the radial functions / (hbar^2/M_n); r = arb, acb or arb_series, r>0"""
    e=(-CC*r*r).exp(); cut=1-e; x0=MU0*r; x=MU*r; Y=(-x0).exp()/x0*cut; T0=(1+3/x0+3/(x0*x0))*(-x0).exp()/x0*cut*cut; T=(1+3/x+3/(x*x))*(-x).exp()/x*cut*cut; T2=T*T; W=1/(1+((r-R0)/AA).exp()); o={}
    for (s,t),(I,P,q,R) in PAR.items():
        if s==S: o[t]=(I*T2+(P+x*(q+x*R))*W)/HMb
    o['y']=OPE*Y/HMb; o['tp']=OPE*T0/HMb
    if MAG: ms,mt=mag(r); o['y']=o['y']+ms; o['tp']=o['tp']+mt
    return o
def ops(S,L,Lp,J):
    if S==0: return arb(-3),arb(0),L*(L+1),0,0
    if L!=Lp: return arb(0),6*arb(J*(J+1)).sqrt()/(2*J+1),0,0,0
    s12=arb(2) if L==J else (arb(-2*(J-1))/(2*J+1) if L==J-1 else arb(-2*(J+2))/(2*J+1)); ls=(J*(J+1)-L*(L+1)-2)//2; return arb(1),s12,L*(L+1),ls,ls*ls
def Vm(S,J,ls,o): # matrix from radials
    M=[]
    for L in ls:
        row=[]
        for Lp in ls:
            ss,s12,l2,l_s,q=ops(S,L,Lp,J); v=ss*o['y']+s12*o['tp']
            if L==Lp: v=v+o['c']+l2*o['l2']
            if S==1:
                v=v+s12*o['t']
                if L==Lp: v=v+l_s*o['ls']+q*o['ls2']
            row.append(v)
        M.append(row)
    return M
def vball(S,J,ls,a,b): # enclosure of V on [a,b] (floats) by the mean value form
    m=arb((a+b)/2); h=arb(b)/2-arb(a)/2; ctx.cap=2; h=arb(0,h.upper()); c=Vm(S,J,ls,radials(S,m)); d=Vm(S,J,ls,radials(S,arb_series([m+h,1]))); return [[c[i][j]+d[i][j][1]*h for j in range(len(ls))] for i in range(len(ls))]
def lo(x): return float(x.lower())*(1-1e-15) if x.lower()>0 else float(x.lower())*(1+1e-15)
CHAN={'1S0':(0,0,[0]),'1D2':(0,2,[2]),'3P0':(1,0,[1]),'3P2':(1,2,[1,3]),'3F4':(1,4,[3,5]),'3H6':(1,6,[5,7])}
# ---------- Riccati certificate
def mabs(x): w,U=np.linalg.eigh((x+x.T)/2); return (U*abs(w))@U.T
def hbase(r): return .0004 if r<1.2 else .0008 if r<2.5 else .002*r/2.5 if r<8 else .0064
def riccati(name,eps_h,n,big=300.,Rend=30.,rec=None):
    """m(r): start diag((l+1)/r) on (0,.02]; piecewise linear; m'+m^2<=W/eps; n jumps m->m+big e e^T; end: m(R)>=-diag(l)/R... here m(R)>=0"""
    S,J,ls=CHAN[name]; d=len(ls); L=np.diag([l*(l+1.) for l in ls]); jumps=[]
    # start cell (0,.02]: V>=0 there as a matrix, so m=diag((l+1)/r) works.  V on (0,.02]: checked in small_r()
    a=.02; m=np.diag([(l+1.)/a for l in ls])-1e-9*np.eye(d); ok=True; mind=1e9; nc=0
    while a<Rend:
        w,U=np.linalg.eigh(m)
        if w[0]<-big and len(jumps)<n: # jump in the direction of the lowest eigenvector
            m=m+(big-w[0])*np.outer(U[:,0],U[:,0]); m=(m+m.T)/2; jumps.append((round(a,4),float(w[0])))
        b=a+min(hbase(a),.015/np.linalg.norm(m,2)); h=b-a; nc+=1; Vb=vball(S,J,ls,a,b); W=np.zeros((d,d)); rad=0.
        for i in range(d):
            for j in range(d): W[i,j]=float(Vb[i][j].mid())/eps_h; rad=max(rad,(float(Vb[i][j].rad())/eps_h+1e-12*abs(W[i,j]))*d)
        W=(W+W.T)/2+L/(b*b)-(rad+1e-9)*np.eye(d)   # l(l+1)/r^2 >= l(l+1)/b^2 on the cell
        D=W-m@m; mp=m+h*D
        for _ in range(9): D=W-(m@m+mp@mp)/2-mabs(m@m-mp@mp)/2; D=(D+D.T)/2; mp=m+h*D
        D=D-1e-7*(1+np.linalg.norm(m,2)**2*1e-4)*np.eye(d); mp=m+h*D
        for q in (m,mp): # D+q^2<=W, with room for rounding
            s=np.linalg.eigvalsh(W-D-q@q)[0]; tol=1e-13*(np.linalg.norm(W,2)+np.linalg.norm(D,2)+np.linalg.norm(q,2)**2)*10
            if s<tol: ok=False
            mind=min(mind,s)
        m=mp-1e-12*(1+np.linalg.norm(mp,2))*np.eye(d); a=b
        if nc>60000: return dict(name=name,ok=False,why='cells',at=a)
        if not np.all(np.isfinite(m)) or np.linalg.norm(m,2)>1e6: return dict(name=name,ok=False,fail_at=a,jumps=jumps)
    end=np.linalg.eigvalsh(m)[0]; return dict(name=name,ok=bool(ok),jumps=jumps,end=float(end),slack=float(mind),cells=nc,R=a)
def small_r(name): # V>=0 on (0,.02]: write T^2, T, Y as r^2,r,r times bounded factors
    S,J,ls=CHAN[name]; r=arb(0.01,0.01); u=lambda mu:(CC*CC*((mu*r)**2+3*mu*r+3)*(-mu*r).exp()*r/mu**3); f=arb(0.9995,0.0006) # (1-e^{-y})/y for 0<y<=.00084
    x=MU*r; T2=(u(MU)*f*f)**2; W=1/(1+((r-R0)/AA).exp()); o={}
    for (s,t),(I,P,q,R) in PAR.items():
        if s==S: o[t]=(I*T2+(P+x*(q+x*R))*W)/HMb
    o['y']=OPE*(CC*r/MU0*(-MU0*r).exp()*f)/HMb; o['tp']=OPE*u(MU0)*f*f/HMb
    if MAG: ms,mt=mag0(r); o['y']=o['y']+ms; o['tp']=o['tp']+mt
    M=Vm(S,J,ls,o)
    if len(ls)==1: return bool(M[0][0]>0),str(M[0][0].str(4))
    return bool(M[0][0]>0) and bool(M[0][0]*M[1][1]-M[0][1]*M[0][1]>0),str(M[0][0].str(4))
if __name__=="__main__":
    t0=time.time(); eh=float(sys.argv[1]) if len(sys.argv)>1 else .0499
    good=True
    for nm,n,e in (('1S0',2,eh),('1D2',1,eh),('3P0',1,eh),('3P2',2,eh),('3F4',0,.05),('3H6',0,.05)): a,b=small_r(nm),riccati(nm,e,n); good&=a[0] and b['ok'] and len(b.get('jumps',[0]*9))<=n and b['end']>=.019; print(a,{k:v if not isinstance(v,(np.floating,list)) else float(v) if isinstance(v,np.floating) else [(float(x),float(y)) for x,y in v] for k,v in b.items()},'t %.0f'%(time.time()-t0),flush=True)
    print('PAIR PART 1','PASSED' if good else 'FAILED')
    print('magnetic term',MAG,'; radii beyond 30 fm: Section 3 of the paper'); print('rss MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
