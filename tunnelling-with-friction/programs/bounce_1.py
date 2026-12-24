# Bounce with exactly ohmic friction. Method 1: t = L tan(theta/2). With w = (1+cos theta)/L one has d/dt = w d/dtheta and
# |d/dt| cos(n theta) = n w cos(n theta) exactly, so there is no box and no tail error. Newton iteration in floating point.
import numpy as np, sys
from numpy.polynomial import polynomial as pol
from potentials import Test, Cubic, facts
def solve(p,eta,L,guess,n=160):
    th=(np.arange(n)+0.5)*np.pi/n; k=np.arange(n); C=np.cos(np.outer(th,k)); Sn=np.sin(np.outer(th,k)); w=(1+np.cos(th))/L; t=L*np.tan(th/2)
    Ci=np.linalg.inv(C); D1=-(Sn*k)@Ci; D2=-(C*k*k)@Ci; A1=(C*k)@Ci; wp=-np.sin(th)/L
    Lin=-(np.diag(w*w)@D2+np.diag(w*wp)@D1)+eta*np.diag(w)@A1
    q=guess(t)
    for it in range(100):
        r=Lin@q+p.V1(q); d=np.linalg.solve(Lin+np.diag(p.V2(q)),r); q=q-min(1,0.3/max(abs(d).max(),1e-99))*d
        if abs(d).max()<1e-12: break
    a=Ci@q; h=np.pi/n; K=2*np.sum(0.5*w*(D1@q)**2)*h; W=2*np.sum(p.V(q)/w)*h; B=0.5*np.pi*np.sum(k*a*a)
    gs,gw=np.polynomial.legendre.leggauss(300); us=pol.polyval(gs,pol.polyder(a)); Uy=np.sum(gw*us**2*(1+gs)**2/(2*L)); q0=a.sum()
    H=np.diag(1/np.sqrt(w))@(Lin+np.diag(p.V2(q)))@np.diag(np.sqrt(w)); neg=int((np.linalg.eigvals(H).real<-1e-7).sum())
    return dict(S=K+W+eta*B,K=K,W=W,B=B,q0=q0,U0=p.V(q0)+eta*Uy/2,V0=p.V(q0),neg=neg,res=abs(r).max(),a=a,L=L)
def value(r,t): return np.cos(np.outer(2*np.arctan(np.atleast_1d(t)/r['L']),np.arange(len(r['a']))))@r['a']
def length(p,eta): s=6.0 if p.name=='test' else 1.0; return 3/s**0.5 if eta<=1 else 1+eta/s
def chain(p,etas,n=160):
    """continuation in eta: start from the frictionless shape, small steps, solution stretched in time"""
    out={}; s=6.0 if p.name=='test' else 1.0
    r=solve(p,0.0,length(p,0),lambda t:1.05/np.cosh(np.minimum(s**0.5*t/2,300))**2,n); cur=0.0
    if 0.0 in etas: out[0.0]=r
    for eta in etas:
        while cur<eta-1e-12:
            new=min(eta,cur+0.25+0.15*cur); f=(1+cur/s)/(1+new/s); old=r
            r=solve(p,new,length(p,new),lambda t:value(old,t*f),n); cur=new
            assert r['res']<1e-7 and 0.9<r['q0']<1.9,(p.name,cur,r['res'],r['q0'])
        out[eta]=r
    return out
if __name__=="__main__":
    if len(sys.argv)>1 and sys.argv[1]=='figure':
        for eta,r in chain(Test(),[0.0,2.0,10.0]).items():
            t=np.linspace(0,5,51); print(eta," ".join("(%.2f,%.4f)"%(x,y) for x,y in zip(t,value(r,t))))
        sys.exit()
    bad=0
    for p in (Test(),Cubic()):
        f=facts(p); print("%s: S_0=%.6f q_b=%.4f V_b=%.4f m=%.4f G=%.4f v_1=%.4f constant of the friction bound %.5f"%(p.name,f['S0'],f['qb'],f['Vb'],f['m'],f['G'],f['v1'],f['c']))
        E=[0.0,0.02,0.1,0.5,1.0,2.0,5.0,10.0,20.0,100.0]; c1=chain(p,E); c2=chain(p,E,120)
        for eta in E:
            r=c1[eta]; r2=c2[eta]; ok=r['S']>=f['S0']+eta*f['c']-1e-9 and abs(r['S']-r2['S'])<1e-6*r['S']; bad+=not ok
            print("%6.2f S=%.6f slope=%s B=%.5f q(0)=%.5f V(q(0))=%.5f U(z(0))=%.0e int(K-V)=%.0e negative=%d ok=%s"%(eta,r['S'],"%.5f"%((r['S']-f['S0'])/eta) if eta else "   -   ",r['B'],r['q0'],r['V0'],r['U0'],r['K']-r['W'],r['neg'],ok))
    print("cubic, limits: 12 zeta(3)/pi^3 = %.5f, 2 pi/9 = %.5f"%(12*1.2020569031595942/np.pi**3,2*np.pi/9))
    print("RESULT bounce_1 bad =",bad)
