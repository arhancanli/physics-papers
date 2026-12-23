import os; HERE=os.path.dirname(os.path.abspath(__file__))
import sys; sys.path.insert(0,HERE)
from core1 import *
EPS=arb("0.00001")
def zcr(k,model,spec,lo,hi):
    f=lambda x: float(threshold(arb(x),k,model,spec,True)[0].mid())
    a,b=lo,hi; fa=f(a); assert fa>0>f(b),(fa,f(b))
    for _ in range(50):
        m=(a+b)/2
        if f(m)>0: a=m
        else: b=m
    m=arb(arb((a+b)/2).str(11,radius=False)); L=m-EPS; H=m+EPS
    dL=threshold(L,k,model,spec)[0]; dH=threshold(H,k,model,spec)[0]
    ok=(dL>0) and (dH<0)
    # nodes: G_in>0 on (0,R], G_out>0 on [R,inf) at the box Z in [L,H]
    Z=L.union(H); z=zeta(Z); R=radius(Z,spec); n=40; pos=True
    for i in range(n):
        s=(arb(i)/n).union(arb(i+1)/n); Gi,Fi=interior(J(acb(-1)),R,z,k,model,s=s)
        # divide by s (k=-1) or s^2 (k=+1): evaluate G/s^p by the same series with leading term split off
        if i==0: continue
        pos&=bool(acb(Gi[0]).real>0)
    # first piece s in (0,1/n]: |G/s-1| resp. |G/s^2-g_2| small: g_n bounds
    # first piece s in (0,1/n]: |g_m|,|f_m| <= C^(m-1), parity leaves only g_p, g_(p+2), ... (p=1 or 2)
    c0,c2=MODEL[model]; C=2*R+2*z; q=C/n
    if k==-1: pos&=bool(q*q/(1-q)<1)
    else: pos&=bool(z*c0/3-C*q*q/(1-q)>0)
    rt=(z*z-1)/(2*z); x0=(8*z*R).sqrt(); x1=(8*z*rt).sqrt(); m2=200; mu=2*(z*z-1).sqrt()
    for i in range(m2):
        x=(x0+(x1-x0)*i/m2).union(x0+(x1-x0)*(i+1)/m2)
        pos&=bool(acb(x).bessel_k(acb(0,mu)).real>0)
    return m,ok,pos,dL,dH,R
CASES=[("ball R=1.2(2.5Z)^1/3 fm",'ball',('A',"1.2")),("ball R=9 fm",'ball',('F',"9")),
 ("shell R=1.2(2.5Z)^1/3 fm",'shell',('A',"1.2")),("ball r0=1.228935",'ball',('A',"1.228935")),
 ("shell R=0.031",'shell',('N',"0.031")),("ball R=10 fm",'ball',('F',"10")),("ball R=8 fm",'ball',('F',"8")),("shell R=9 fm",'shell',('F',"9")),("shell r0=1.228935",'shell',('A',"1.228935")),
 ("ball R=11 fm",'ball',('F',"11")),("shell R=11 fm",'shell',('F',"11"))]
if __name__=='__main__':
    print("START",flush=True)
    for name,mod,spec in CASES:
        for k,lev in ((-1,'1s1/2'),(1,'2p1/2')):
            m,ok,pos,dL,dH,R=zcr(k,mod,spec,150.0,195.0 if spec==('N','0.031') or name=='shell R=11 fm' else 189.5)
            print(f"{name:30s} {lev} Zcr = {m.str(11,radius=False)} +- 1e-5  sign_ok={ok} nodeless={pos} R={float(R):.6f} D-={dL.str(3)} D+={dH.str(3)}",flush=True)
    print("RESULT done")
