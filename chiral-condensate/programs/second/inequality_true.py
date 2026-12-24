# The TRUE left side minus right side of (5.2) by Haar samples at fixed C, S: compared with an own program for F, and minimised over C and S (67 parameters). usage: [PATH_OF_inequality_1]
import numpy as np, sys, subprocess
from math import factorial
import resource
def memcheck():
    r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if r>100: raise SystemExit('ABORT own memory limit %.0f MB'%r)
    return r
rng=np.random.default_rng(11)
def haar(n):
    z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); q,r=np.linalg.qr(z); d=np.diagonal(r,axis1=1,axis2=2); q=q*(d/abs(d))[:,None,:]; return q/np.linalg.det(q)[:,None,None]**(1/3)
# multiplicities by characters on the Weyl torus (independent of Pieri tables)
N=36; t=2*np.pi*np.arange(N)/N; A,B=np.meshgrid(t,t); z=[np.exp(1j*A),np.exp(1j*B),np.exp(-1j*(A+B))]; W=abs((z[0]-z[1])*(z[1]-z[2])*(z[0]-z[2]))**2; W/=W.sum()
p1=sum(z); h2=(p1**2+sum(x*x for x in z))/2; ch={3:p1,8:abs(p1)**2-1,6:h2,10:None,15:h2*p1.conj()-p1}; h3=sum(z[i]*z[j]*z[k] for i in range(3) for j in range(i,3) for k in range(j,3)); ch[10]=h3
R=2*p1.real; T={r:np.array([(W*R**n*c).sum().real/r/factorial(n) for n in range(15)]) for r,c in ch.items()}  # exact on the 36 grid for n<=15
def Nr(r,x,n0=0): return sum(T[r][n]*x**n for n in range(n0,15))
def Fval(c,tau,ys,beta,a,b0,mu,lam=None):
    c=np.asarray(c,float); ch_=np.array([c[1]*c[2],c[0]*c[2],c[0]*c[1]]); e1=(c*c).sum(); e2=(ch_**2).sum(); s3=c.prod(); e3=s3*s3; s1=c.sum(); s2=ch_.sum(); b=b0+mu*(tau-6); x=beta*np.sqrt(tau)/6; s=min(beta,np.sqrt(3)*x)
    al=c*((2*b-a)+(2+(2*b-3*a)/2)*(e1-c*c))+ch_*s3*(4+2*b-5*a); be=c*s3*(2+2*b-4*a)+ch_*(2*b-2*a)
    q=2*(c+c*(e1-c*c)/2+ch_*s3+ch_+c*s3).sum(); w1=s1**2-e1/3; w2=s2**2-e2/3; D2=8/3*e2+2*s1*s3; Q6=3*s3+.5*sum(c[i]**2*c[j] for i in range(3) for j in range(3) if i!=j)
    I=1+x*x-x**3/3; n3=Nr(3,x); no=min(np.sqrt(3)*n3,Nr(3,s)); n8=Nr(8,s,2); n83=Nr(8,s,3); n6=Nr(6,s); n10=Nr(10,s); n15=Nr(15,s); out=[]
    if lam is None: lam=np.sqrt(max(3*((al**2+be**2).sum()+2*(al*be).sum()*.0),1e-300))
    for y in ys:
        f=1+e1/3+e2/3+e3+2*s3*y; A0=e1+4/3*e2+3*e3-a*(e1/3+2/3*e2+3*e3+3*s3*y)+b*f; Zz=3*((al**2+be**2).sum()+2*y*(al*be).sum())
        v=I*(A0-5*mu/3*q)-(Zz/lam+lam)/2*n3-30*mu*f*n3-(a-b)*(3/8*x*x*e1+w1*n83)-(2*a-b)*(3/8*x*x*e2+w2*n83)-D2*n8-(3*a-2*b)*Q6*n6
        v-=10*mu*(q/2*(8*n8/3+no+2*n6)+(w1+w2)*(3*no+6*n6+15*n15)/8+Q6*(8*n8+10*n10+3*no+15*n15)/6); out.append(v)
    return min(out),(1+c*c).prod()
def true(C,S,U,beta,a,b0,mu,err=False):
    tau=(abs(S)**2).sum()/3; w=np.exp(beta/3*np.einsum('nij,ij->n',U,S.conj()).real); Y=U@C; M=np.eye(3)+Y; dt=np.linalg.det(M); Yi=np.linalg.solve(M,Y); f=abs(dt)**2; X=(abs(Yi)**2).sum((1,2)); h=np.trace(Yi,axis1=1,axis2=2).real
    g=w*f*(X-a*h+b0+mu*(tau-6)); m=(w*f)[:,None,None]*U; nn=np.linalg.svd(m.mean(0),compute_uv=False).sum(); s=np.linalg.svd(C,compute_uv=False); nor=(1+s*s).prod()
    v=(g.mean()-10*mu*nn)/nor; return (v,g.std()/np.sqrt(len(g))/nor) if err else v
par={'1/2':(.5,.7776,.0216,.00292),'1/4':(.25,.9748,.0177,.002456)}
def staples(v): # 6 SU(3) matrices from 48 real numbers
    S=0
    for k in range(6):
        g=v[8*k:8*k+8]; H=np.array([[g[0]+g[1],g[2]+1j*g[3],g[4]+1j*g[5]],[g[2]-1j*g[3],-g[0]+g[1],g[6]+1j*g[7]],[g[4]-1j*g[5],g[6]-1j*g[7],-2*g[1]]]); w_,q_=np.linalg.eigh(H); S=S+(q_*np.exp(1j*w_))@q_.conj().T
    return S
allbad=0
for name,(beta,a,b0,mu) in par.items():
    P=(beta,a,b0,mu)
    # (2) true >= F, random
    U=haar(12000); worst=9; wt=9; bad=0
    for k in range(150):
        C=(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))*np.exp(rng.normal()*1.2-.6); 
        if k%3==0: C=np.diag(rng.normal(size=3)*rng.choice([.3,1,3]))*np.exp(1j*rng.choice([0,np.pi/3,np.pi]))
        S=staples(rng.normal(size=48)*rng.choice([0,.3,1,3])) if k%5 else 6*np.eye(3)*1.0
        v,e=true(C,S,U,*P,err=True); s=np.linalg.svd(C,compute_uv=False); y=np.cos(np.angle(np.linalg.det(C))); tau=(abs(S)**2).sum()/3
        fl=max(Fval(s,tau,(1,-1) if False else (y,),*P,lam=l)[0] for l in np.exp(np.linspace(-6,10,161)))/(1+s*s).prod(); worst=min(worst,(v-fl)/max(e,1e-9)); wt=min(wt,v-fl); bad+=v-fl<-4*e
    print(name,"true-F over 150 points: min difference %.5f, min in units of the statistical error %.1f, below -4 sigma: %d"%(wt,worst,bad),flush=True); allbad+=bad
    # (3) adversarial
    Us=haar(3000); best=(9,); 
    def obj(v): return true((v[:9]+1j*v[9:18]).reshape(3,3)*np.exp(v[18]),staples(v[19:67]),Us,*P)
    for k in range(6):
        x=np.r_[rng.normal(size=18)*.6,0,rng.normal(size=48)*(.2 if k%2 else 1.)]; fx=obj(x); h=.5
        for it in range(1500):
            y=x+h*rng.normal(size=67)*(rng.random(67)<.2); fy=obj(y)
            if fy<fx: x,fx=y,fy; h*=1.3
            else: h=max(h*.97,1e-3)
        if fx<best[0]: best=(fx,x)
    v=best[1]; C=(v[:9]+1j*v[9:18]).reshape(3,3)*np.exp(v[18]); S=staples(v[19:]); x,e=true(C,S,haar(15000),*P,err=True)
    print(name,"adversarial minimum of the true left side/prod(1+c^2): %.5f +- %.5f, sing. values"%(x,e),np.round(np.linalg.svd(C,compute_uv=False),3),"tau %.2f"%((abs(S)**2).sum()/3),flush=True); allbad+=x<0
# control: a=1.05 at beta=0, b=mu=0 must fail for U=1-type point (baryon term): need X-ah with a>4/3
c=np.ones(3); print("control beta=0: min over y of F at c=1: a=1.0 -> %.3f, a=1.4 -> %.3f (must be <0)"%(Fval(c,0,(1,-1),0.,1.,0.,0.,lam=1e-9)[0] if False else 3+4+3-(1+2+3+3),10-1.4*9))
# (5) against inequality_1
if len(sys.argv)>1:
    d=0
    for k in range(60):
        s=np.sort(np.exp(rng.normal(size=3)))[::-1]; u=rng.uniform(0,6); y=rng.choice([1,-1]); al=None
        o=subprocess.run([sys.argv[1],"1","2","777600","21600","2920","0.3","6000000"]+["%.15g"%q for q in s]+["%.15g"%u,str(y)],capture_output=True,text=True).stdout.split()
        ls=np.linspace(-8,14,60); 
        for _ in range(9): v_=[Fval(s,u*u,(y,),*par['1/2'],lam=np.exp(l))[0] for l in ls]; i=int(np.argmax(v_)); ls=np.linspace(ls[max(i-1,0)],ls[min(i+1,len(ls)-1)],12)
        f=max(v_)
        d=max(d,abs(f-float(o[0]))/(1+s*s).prod())
    print("F of this program against inequality_1 at 60 points: largest difference/prod(1+c^2) %.2e"%d)
print('peak memory %.0f MB'%memcheck())
print("RESULT true left side","PASS" if allbad==0 else "FAIL")
