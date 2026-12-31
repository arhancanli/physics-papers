"""PROGRAM 1 for the constants of sections 5 and 9 (31 Dec 2026), in ball arithmetic (python-flint, Arb). Replaces delta and Cs of glue.py, glueb.py (25 Dec), where (1) sources in high modes and unresolved sources in low modes were not added jointly, (2) the turned angle psi=theta+phi(r) was forgotten
in the unresolved part of the cells. New: |Lap w| through the normal operator, modes one by one, and the error is measured in the equivalent norm |Pi_1 g|^2+s|(1-Pi_1)g|^2 (section 5.1).   usage: budget.py SOL POTS [bad]   (bad: bound of f_u+5.42 times 1.1: the main inequality must fail). (F2), DPOT, 4.5e-4: pot_a.py"""
import sys, os, numpy as np; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from flint import arb, ctx; ctx.prec=120
from core2 import Background
Q=lambda a,b=1: arb(a)/arb(b); up=lambda x: float(x.upper())*(1+1e-15); OM=arb("1.3660379085573","4e-10"); E16=Q(16,10); C0=Q(468,100); BAD="bad" in sys.argv; F1=Q(1534,100)*(Q(11,10) if BAD else 1); F2=Q(1042,100)      # f_u in [-20.76,9.92], sigma=5.42, F1=15.34; |f_v|<=1/(4 a eps)<10.42; c0=sigma-.1-.64
qj=lambda j: OM*abs(j)-OM/2 if j else arb(0)
def inv_least(j):                                          # 1/min_p |(p^2+c0)+i max(q-1.6p,0)|: H(p)=(p^2+c0)^2+(q-1.6p)^2 is convex on [0,q/1.6]: H>=H(p1)-|H'(p1)|q/1.6 for any p1; beyond q/1.6 the modulus grows
    q=qj(j)
    if not j: return 1/C0
    r=np.roots([4,0,4*4.68+2*2.56,-3.2*float(q.mid())]); p1=arb(float(r[np.abs(r.imag)<1e-9].real[0])); h=(p1*p1+C0)**2+(q-E16*p1)**2-abs(4*p1*(p1*p1+C0)-2*E16*(q-E16*p1))*q/E16; e=(q/E16)**2+C0; return 1/h.min(e*e).sqrt()
G={j:inv_least(j) for j in range(0,460)}; K={j:1/(Q(81,100)+qj(j)**2).sqrt() for j in G}
def D(j): s=G[j]; m=1/(2*C0); return (s*(1-C0*s)).sqrt() if s<m else (1/(4*C0)).sqrt()
rr=arb(float(1.35)); h=lambda r: Q(16,10)-Q(8,10)/r-Q(64,100)*(r-1)**2; LOW=h(rr)+abs(Q(8,10)/rr**2-Q(128,100)*(rr-1)); assert LOW<Q(94,100)            # sup |-Lap rho+rho'^2| on [1,2]: concave function below its tangent; elsewhere <=.64
z=lambda j: 1+E16*D(j)+LOW*G[j]
def cell(j,hc,nt,a,a1): return hc*hc/arb((nt-1)*nt*(nt+1)*(nt+2)).sqrt()*(z(j)+D(j)+G[j]/4+2*j*a*(D(j)+G[j]/2)+(j*a1+j*j*a*a)*G[j])
def disc(j,n): N=min(abs(n+j),abs(n-j))+24; return (arb(2).sqrt()*z(j)+3*D(j))/(N*(N+2))                    # both signs of j
F1f=15.34*(1.1 if BAD else 1)
def joint(P,rows=None):                                              # sup of F1 sqrt(sum X_i a_i^2)+F2 sqrt(sum Y_i a_i^2), sum a_i^2=1: for every p,q>0 at most the largest of F1(p+X_i/p)/2+F2(q+Y_i/q)/2
    X=np.array([[up(x),up(y)] for x,y in P])**2*(1+1e-14); W=X[[not ((X[:,0]>=v[0])&(X[:,1]>=v[1])&((X[:,0]>v[0])|(X[:,1]>v[1]))).any() for v in X]]; f=lambda p,q: max(F1f*(p+a/p)/2+10.42*(q+b/q)/2 for a,b in W)
    ps=np.sqrt(W[:,0].max())*np.linspace(.8,1.05,126); qs=np.geomspace(np.sqrt(W[:,1].max())/200,np.sqrt(W[:,1].max())*1.1,200); v=np.max([F1f*(ps[:,None]+a/ps[:,None])/2+10.42*(qs[None]+b/qs[None])/2 for a,b in W],axis=0); i,k=np.unravel_index(v.argmin(),v.shape); p,q=arb(float(ps[i])),arb(float(qs[k])); o=arb(0)
    for x,y in P: o=o.max(F1*(p+x*x/p)/2+F2*(q+y*y/q)/2)
    if rows is None: return o
    b=arb(0)                                               # with the border rows: |first|^2+64 sum t_j^2 a_j^2, |first|<=sum l_j a_j^2<=o, so at most the largest of o l_j+64 t_j^2 (t_j: whole unresolved part of the mode j, cells and disk)
    for (x,y),t in zip(P,rows): b=b.max(o*(F1*(p+x*x/p)/2+F2*(q+y*y/q)/2)+64*t*t)
    return o,b
hi=lambda M: [(G[j],K[j]*G[j]) for j in range(M+1,460)]                       # both factors fall with |j|: the modes beyond 459 are covered by the last one
bg=Background(sys.argv[1]); pot=np.load(sys.argv[2]); ag,nod=pot["ag"],pot["nodes"]; k_,b_=bg.k,bg.be
A={"program 1":(Q(1,4),10,arb(float(np.abs(ag).max()))*(1+Q(1,10**9)),arb(float(np.abs(np.diff(ag)/np.diff(nod)).max()))*(1+Q(1,10**9))),"program 2":(Q(1,3),12,arb(k_)+arb(b_)/4,arb(k_)/Q(3,2)+arb(b_)/4)}      # half length, degrees, sup|phi'|, sup|phi''|
ex=lambda x: (-x).exp(); com=lambda c,th,gap,tau: (lambda c: ex(Q(gap,10)*Q(tau,10))*(2*((2/(4*c*(1-Q(th,10)))).sqrt()+max(Q(8,10),Q(tau-8,10))*arb(2).sqrt()/c)+(Q(600,225)+Q(1,14))*arb(2).sqrt()/c))(c-Q(1,10000))      # slope max(.8,|.8-tau|); c-1e-4: potentials of the true spiral (pot_a.py)
cA=com(3,7,33,18).max(com(4,8,33,18)); cB=com(2,7,20,10).max(com(2,8,20,10)); d40=joint(hi(40)); SER=Q(45,100000); S2=lambda q2: (Q(q2,10000)+SER)**2
print("|Gamma_33|<=%.6f, |Gamma_41|<=%.6f, delta(|j|>40)=%.5f, commutators %.4f (96..139), %.4f (n>=140)"%(up(G[33]),up(G[41]),up(d40),up(cA),up(cB))); ok=True
for name,(hc,nt,a,a1) in A.items():
    ce={j:cell(j,hc,nt,a,a1) for j in range(33)}; dn={}
    for n in range(0,96): dn[n]=joint(hi(32)+[(lambda t: (t,K[j]*t))((ce[j]**2+disc(j,n)**2).sqrt()) for j in range(33)])
    bo={}
    for n in (0,1): t=[(ce[j]**2+disc(j,n)**2).sqrt() for j in range(33)]; dn[n],bo[n]=joint(hi(32)+[(x,K[j]*x) for j,x in enumerate(t)],[arb(0)]*len(hi(32))+t)
    n_=max(dn,key=lambda n: up(dn[n])); do=joint(hi(32)+[(ce[j],K[j]*ce[j]) for j in range(33)]); print("%s: unresolved part: cells <=%.5f, disk <=%.5f; joint delta: n=0 %.5f, n=1 %.5f, worst n=%d %.5f; cells only %.5f"%(name,max(up(x) for x in ce.values()),max(up(disc(j,0)) for j in range(33)),up(dn[0]),up(dn[1]),n_,up(dn[n_]),up(do)))
    for q2 in (5000,)+((4909,) if name=="program 1" else ()):
        o=[]
        for rest in (dn[n_]**2+S2(q2),do**2+cA**2+S2(q2)): s=arb(float(max(.75,np.sqrt(up(rest)/.6)))); o.append((s,s*Q(6,10)+rest/s,Q(6,10)+rest))
        big=cB**2+d40**2+S2(q2); m=[Q(4,10)+bo[n]+S2(q2) for n in (0,1)]; Cs=[Q(4,10).sqrt()/w/(1-x.sqrt()) for x,w in zip(m,(Q(3,100),Q(2,100)))]; ok&=all(x[1]<1 for x in o) and big<1 and Cs[0]<192 and Cs[1]<288
        print("%s, q2<=%.4f: |E|^2 in the norm with s=%.3f: n<=95 %.5f, 96..139 %.5f (with s=1: %.5f, %.5f); terms core %.4f, tail/s %.4f, high/s %.4f; n>=140 %.5f; Omega_0 %.5f, Omega_1 %.5f; Cs<=%.2f, %.2f"%(name,q2/1e4,float(o[0][0].mid()),up(o[0][1]),up(o[1][1]),up(o[0][2]),up(o[1][2]),.6*float(o[0][0].mid()),up(S2(q2)/o[0][0]),up(dn[n_]**2/o[0][0]),up(big),up(m[0]),up(m[1]),up(Cs[0]),up(Cs[1])))
print("RESULT budget: %s"%("PASS" if ok else "FAIL"))
