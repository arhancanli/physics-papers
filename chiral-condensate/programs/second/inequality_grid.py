# F in homogeneous coordinates t=c/(1+c) (infinity included), own program: grid over t1>=t2>=t3, tau in [0,36], one lam for y=+1,-1, then local descent; controls with wrong numbers
import numpy as np, sys
from math import factorial
import resource
def memcheck():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if r>100: raise SystemExit('ABORT own memory limit %.0f MB'%r)
    return r
rng=np.random.default_rng(1)
N=36; t=2*np.pi*np.arange(N)/N; A,B=np.meshgrid(t,t); z=[np.exp(1j*A),np.exp(1j*B),np.exp(-1j*(A+B))]; W=abs((z[0]-z[1])*(z[1]-z[2])*(z[0]-z[2]))**2; W/=W.sum()
p1=sum(z); h2=(p1**2+sum(x*x for x in z))/2; h3=sum(z[i]*z[j]*z[k] for i in range(3) for j in range(i,3) for k in range(j,3)); ch={3:p1,8:abs(p1)**2-1,6:h2,10:h3,15:h2*p1.conj()-p1}
T={r:np.array([(W*(2*p1.real)**n*c).sum().real/r/factorial(n) for n in range(15)]) for r,c in ch.items()}
print("norms int|chi|^2:",[round(float((W*abs(c)**2).sum()),9) for c in ch.values()])
def Nr(r,x,n0=0): return sum(T[r][n]*x**n for n in range(n0,15))
def F(t,tau,P,nl=9):
    beta,a,b0,mu=P; o=1-t; H=lambda e:np.prod([ (o[i]**2 if e[i]==0 else t[i]*o[i] if e[i]==1 else t[i]**2) for i in range(3)],axis=0)
    un=lambda i,k:[k if j==i else 0 for j in range(3)]; hatm=lambda i,k:[0 if j==i else k for j in range(3)]
    one=H([0,0,0]); e1=sum(H(un(i,2)) for i in range(3)); e2=sum(H(hatm(i,2)) for i in range(3)); s3=H([1,1,1]); e3=H([2,2,2]); s2=sum(H(hatm(i,1)) for i in range(3)); s31=H([2,1,1])+H([1,2,1])+H([1,1,2])
    c21=sum(H([2 if k==i else 1 if k==j else 0 for k in range(3)]) for i in range(3) for j in range(3) if i!=j)
    b=b0+mu*(tau-6); x=beta*np.sqrt(tau)/6; s=np.minimum(beta,np.sqrt(3)*x); Zp=Zm=q=0
    for j in range(3):
        k,l=(j+1)%3,(j+2)%3; E=lambda ej,ek,el:H([ {j:ej,k:ek,l:el}[m] for m in range(3)])
        co=E(1,2,0)+E(1,0,2); al=E(1,0,0)*(2*b-a)+co*(2+b-1.5*a)+E(1,2,2)*(4+2*b-5*a); be=E(2,1,1)*(2+2*b-4*a)+E(0,1,1)*(2*b-2*a); Zp=Zp+3*(al+be)**2; Zm=Zm+3*(al-be)**2; q=q+2*(E(1,0,0)+co/2+E(1,2,2)+E(0,1,1)+E(2,1,1))
    w1=2/3*e1+2*s2; w2=2/3*e2+2*s31; D2=8/3*e2+2*s31; Q6=3*s3+c21/2; I=1+x*x-x**3/3; n3=Nr(3,x); no=np.minimum(np.sqrt(3)*n3,Nr(3,s)); n8=Nr(8,s,2); n83=Nr(8,s,3); n6=Nr(6,s); n10=Nr(10,s); n15=Nr(15,s)
    com=(a-b)*(3/8*x*x*e1+w1*n83)+(2*a-b)*(3/8*x*x*e2+w2*n83)+D2*n8+(3*a-2*b)*Q6*n6+10*mu*(q/2*(8*n8/3+no+2*n6)+(w1+w2)*(3*no+6*n6+15*n15)/8+Q6*(8*n8+10*n10+3*no+15*n15)/6)+I*5*mu/3*q
    best=-np.inf
    for w in np.linspace(0,1,nl):
        lam=np.sqrt(np.maximum(w*Zp+(1-w)*Zm,1e-30)); v=np.inf
        for y,Z in ((1,Zp),(-1,Zm)):
            f=one+e1/3+e2/3+e3+2*s3*y; A0=e1+4/3*e2+3*e3-a*(e1/3+2/3*e2+3*e3+3*s3*y)+b*f; v=np.minimum(v,I*A0-(Z/lam+lam)/2*n3-30*mu*f*n3-com)
        best=np.maximum(best,v)
    return best/np.prod([o[i]**2+t[i]**2 for i in range(3)],axis=0)
par={'beta 1/2':(.5,.7776,.0216,.00292),'beta 1/4':(.25,.9748,.0177,.002456),'control beta 0.6 same numbers':(.6,.7776,.0216,.00292),'control beta 1/2, b=0.0190':(.5,.7776,.0190,.00292)}
g=np.linspace(0,1,41); T3=np.array([(p,q,r) for p in g for q in g if q<=p for r in g if r<=q]).T; taus=np.linspace(0,1,25)**2*36
ok=True
for name,P in par.items():
    lo=[]
    for ta in taus: v=F(T3,ta,P); i=np.argsort(v)[:4]; lo+=[(v[k],*T3[:,k],ta) for k in i]
    lo.sort(); best=lo[0]
    for r in lo[:8]:
        ob=lambda u: float(F(np.clip(u[:3],0,1),min(max(u[3],0),1)*36,P,41)); x=np.r_[r[1:4],r[4]/36]; fx=ob(x); h=.03
        for it in range(500):
            y=np.clip(x+h*rng.normal(size=4)*(rng.random(4)<.6),0,1); fy=ob(y)
            if fy<fx: x,fx=y,fy; h*=1.3
            else: h*=.96
        if fx<best[0]: best=(fx,*x[:3],36*x[3])
    memcheck(); ok&=(best[0]<0)==name.startswith("control")
    print(name,"| grid minimum %.6f, after descent %.6f at t="%(lo[0][0],best[0]),np.round(best[1:4],4),"tau %.3f"%best[4],flush=True)
print('peak memory %.0f MB'%memcheck())
print("RESULT grid","PASS" if ok else "FAIL","(positive at the certified numbers, negative in both controls)")
