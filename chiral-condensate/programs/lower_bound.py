# The lower bound F of (6.11) as a floating-point function (F divided by 1+e1+e2+e3), for arbitrary beta, a, b, mu
import numpy as np, math
# integer data: int (T+Tbar)^n chi_r for SU(3), r=(p,q)
def fuse(d):
    out={}
    for (p,q),m in d.items():
        for (x,y) in ((p+1,q),(p-1,q+1),(p,q-1),(p,q+1),(p+1,q-1),(p-1,q)):
            if x>=0 and y>=0: out[(x,y)]=out.get((x,y),0)+m
    return out
NMAX=40; pw=[{(0,0):1}]
for _ in range(NMAX): pw.append(fuse(pw[-1]))
dim=lambda r:(r[0]+1)*(r[1]+1)*(r[0]+r[1]+2)//2
def ser(r,x,n0=0,n1=NMAX): return sum(pw[n].get(r,0)*np.asarray(x,float)**n/math.factorial(n) for n in range(n0,n1+1))/dim(r)
def low(c,phi,tau,beta,a,b,mu):
    c1,c2,c3=c; b=b+mu*(tau-6); x=beta*np.sqrt(tau)/6; s1x=beta*np.minimum(6,np.sqrt(3*tau))/6
    e1=c1**2+c2**2+c3**2; ch=(c2*c3,c1*c3,c1*c2); e2=ch[0]**2+ch[1]**2+ch[2]**2; s1=c1+c2+c3; s2=sum(ch); s3=c1*c2*c3; e3=s3**2
    ph=np.exp(-1j*phi); co=np.cos(phi)
    n3=ser((1,0),x); n3o=np.minimum(np.sqrt(3)*n3,ser((1,0),s1x)); n8=ser((1,1),s1x,2); n83=ser((1,1),s1x,3); n6=ser((2,0),s1x); n15=ser((2,1),s1x); n10=ser((3,0),s1x)
    Af=1+e1/3+e2/3+e3+2*s3*co
    A0=e1+4*e2/3+3*e3-a*(e1/3+2*e2/3+3*e3+3*s3*co)+b*Af
    zz=0; qq=0; dl=0
    for cj,cc in zip((c1,c2,c3),ch):
        z=cj*((2*b-a)+(2+.5*(2*b-3*a))*(e1-cj**2))+cc*s3*(4+2*b-5*a)+ph*(cj*s3*(2+2*b-4*a)+cc*(2*b-2*a))
        q=2*(cj+.5*cj*(e1-cj**2)+cc*s3+ph*(cc+cj*s3)); zz=zz+abs(z)**2; qq=qq+abs(q)
        o=s1-cj; dl=dl+cj**2*(o**2-(e1-cj**2)/3)
    Q6=1.5*s3+.5*s1*s2; w1=s1**2-e1/3; w2=s2**2-e2/3; m=10*mu
    K0=A0-m/6*qq
    Il=1+beta**2*tau/36-(beta/6)**3*tau**1.5/3; Iu=ser((0,0),x)
    r=np.where(K0>0,Il,Iu)*K0-np.sqrt(3*zz)*n3-m*Af*3*n3
    r=r-abs(b-a)*(beta**2*tau*e1/96+w1*n83)-abs(b-2*a)*(beta**2*tau*e2/96+w2*n83)-(dl+4*e2/3)*n8-abs(2*b-3*a)*Q6*n6
    r=r-m*(.5*qq*(8/3*n8+n3o+2*n6)+(w1+w2)*(3*n3o+6*n6+15*n15)/8+Q6*(8*n8+10*n10+3*n3o+15*n15)/6)
    return r/(1+e1+e2+e3)
