# Table 1, Figure 1 and the example after Proposition 7. Estimates: N like magnetic layers, each = two interfaces; interface transmission from measured interface resistances (all channels alike).
# columns: random (phases of spacers and magnets independent and uniform), equal (all spacers equal, all magnets equal, phases uniform), resistors. Ranges: inputs at their error limits.
import numpy as np, itertools
from scipy.special import ellipk
v,w=np.polynomial.legendre.leggauss(500)
def conical(l,z):
    eta=np.arccosh(z)
    if eta<1e-7: return np.ones(len(l))
    x=(v+1)/2*np.sqrt(eta); u=eta-x*x; k=2*x/np.sqrt(2*np.sinh((eta+u)/2)*np.sinh(x*x/2))*w/2*np.sqrt(eta)*np.sqrt(2)/np.pi
    return np.cos(np.outer(l,u))@k
lam=(np.arange(900)+.5)*.0133; dnu=2*np.pi*lam*np.tanh(np.pi*lam)/np.cosh(np.pi*lam)*.0133
n=600; ph=2*np.pi*(np.arange(n)+.5)/n
def amp(T): R=1-T; return np.sqrt(1-T*T/abs(1-R*np.exp(1j*ph))**2)      # reflection amplitude of a magnet = two interfaces with inner phase ph
def one(AR,g,kF,N):
    G=3.8740e-5*(kF*1e9)**2/(4*np.pi); t=[1/(1+AR*1e-15*(1-s*g)*G) for s in (1,-1)]; h=N//2; m=N-h
    x,y=[conical(lam,2/T-1)**2 for T in t]; I=lambda p,q: np.sum(dnu*x**p*y**q); rnd=(I(N,0)+I(0,N))/(I(m,h)+I(h,m))-1
    r=[1/T-1 for T in t]; res=(1/(1+2*N*r[0])+1/(1+2*N*r[1]))/(1/(1+2*m*r[0]+2*h*r[1])+1/(1+2*h*r[0]+2*m*r[1]))-1
    a,b=amp(t[0]),amp(t[1]); A,B=np.arctanh(a),np.arctanh(b); P=np.mean(1-a*np.tanh(N*A))+np.mean(1-b*np.tanh(N*B))
    aa,bb=a[:,None],b[None]; X,Y=A[:,None],B[None]; f=lambda p,q,X,Y,aa,bb: np.mean(1-((aa+bb)*np.tanh(p*X+q*Y)+(aa-bb)*np.tanh(p*X-q*Y))/2)
    AP=f(m,h,X,Y,aa,bb)+f(m,h,Y,X,bb,aa); return rnd,P/AP-1,res,P,AP
for name,AR,dA,g,dg in (("Co/Cu",1.02,.10,.77,.04),("Fe/Cr",1.6,.15,-.7,.15)):
    for N in (2,3,4,6,10,50):
        c=one(AR,g,13.6,N); z=[one(AR+i*dA,g+j*dg,13.6,N) for i in (-1,1) for j in (-1,1)]
        print("%s N=%2d random %.0f %% (%.0f to %.0f) | equal spacers %.0f %% (%.0f to %.0f) | resistors %.0f %% (%.0f to %.0f) | equal: G_P %.3f G_AP %.3f"%((name,N)+sum(((100*c[k],100*min(q[k] for q in z),100*max(q[k] for q in z)) for k in range(3)),())+c[3:]))
# Figure 1: Co/Cu, excess in per cent for N = 2..12
for k,name in enumerate(("random","equal","resistors")): print("Figure 1 "+name+": "+" ".join("(%d,%.1f)"%(N,100*one(1.02,.77,13.6,N)[k]) for N in range(2,13)))
# Proposition 7, example: amplitudes a=.46, b=.82, N=4
def Lam(al):
    t=0
    for j in range(1,len(al)): u,v2=2*sum(al[:j]),2*sum(al[j:]); t+=np.sinh(u)*np.sinh(v2)/(np.cosh(u)+np.cosh(v2))
    return t
a,b=.46,.82; A,B=np.arctanh(a),np.arctanh(b); th=np.tanh
P=2-a*th(4*A)-b*th(4*B); Q=2-(a+b)*th(2*(A+B))-(a-b)*th(2*(A-B)); LP=max(Lam([A]*4),Lam([B]*4)); LQ=max(Lam([A,B,A,B]),Lam([B,A,B,A]))
x,y=[conical(lam,2/(1-r*r)-1) for r in (a,b)]; I=lambda p,q: np.sum(dnu*x**p*y**q); q=(I(4,0)+I(0,4))/(2*I(2,2))
print("Proposition 7, a=.46 b=.82 N=4: equal spacers G_P/G_AP=%.4f, Lambda_P=%.2f Lambda_AP=%.2f, order kept for |eps_j| <= %.4f rad"%(P/Q,LP,LQ,np.log(P/Q)/(LP+LQ)))
g=q**(1/3); de=(g-1)/(g+1); from scipy.optimize import brentq
f=lambda s: 2*sum(np.exp(-m*m*s*s/2) for m in range(1,60))-de
print("    random spacers G_P/G_AP=%.4f, order kept for density deviation delta < %.4f, normal deviations with spread >= %.3f rad"%(q,de,brentq(f,.5,9)))
print("RESULT materials done")
