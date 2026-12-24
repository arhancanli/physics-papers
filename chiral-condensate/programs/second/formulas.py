# Formulas (6.1), (6.2), the expression for fh, the averages (6.3), the triplet coefficients (6.4), and the partition function of a column in Section 7, at one generic C
import numpy as np
ok=[]
def say(name,x,tol): ok.append(x<=tol); print("%-34s %.2e (allowed %.0e)"%(name,x,tol))
rng=np.random.default_rng(1); n=400000
z=rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]; U=q/np.linalg.det(q)[:,None,None]**(1/3)
w=np.exp(2j*np.pi/3); phi=1.1; U=np.concatenate([U,U*w,U*w*w]); W=U*np.exp(1j*phi/3)
c=np.array([.9,.6,.35]); h=np.array([c[1]*c[2],c[0]*c[2],c[0]*c[1]]); s3=c.prod(); e1=(c*c).sum(); e2=(h*h).sum(); D=np.diag(c); A=np.eye(3)+W@D
det=np.linalg.det(A); Wd=np.einsum('nii->ni',W); eps1=Wd@c; ph=np.exp(1j*phi); eps2=ph*(Wd.conj()@h); say('(6.1)',abs(det-(1+eps1+eps2+ph*s3)).max(),1e-12)
G=D@np.linalg.inv(A); fX=abs(det)**2*(abs(G)**2).sum((1,2))
P=np.zeros_like(W)
for i in range(3):
    for j in range(3): P[:,i,j]=(c[j] if i==j else 0)+((c[i]*(eps1-c[i]*Wd[:,i])) if i==j else -c[i]*c[j]*W[:,j,i])+s3*ph*W[:,i,j].conj()
say('(6.2), fX',abs(fX-(abs(P)**2).sum((1,2))).max(),1e-11)
f=abs(det)**2; fh=((eps1+2*eps2+3*ph*s3)*det.conj()).real; hh=np.einsum('nij,nji->n',W@D,np.linalg.inv(A)).real; say('fh',abs(fh-f*hh).max(),1e-11)
y=np.cos(phi); se=len(U)**-.5
for name,v,m in (('f',f,1+e1/3+e2/3+s3**2+2*s3*y),('fX',fX,e1+4/3*e2+3*s3**2),('fh',fh,e1/3+2/3*e2+3*s3**2+3*s3*y)): say('(6.3), mean of '+name,abs(v.mean()-m),5*v.std()*se)
a,b=.7776,.07; g=fX-a*fh+b*f
for j in range(3):
    al=c[j]*(2*b-a)+c[j]*(e1-c[j]**2)*(2+b-1.5*a)+h[j]*s3*(4+2*b-5*a); be=h[j]*(2*b-2*a)+c[j]*s3*(2+2*b-4*a); t=(g*Wd[:,j].conj()); say('(6.4), z_%d'%(j+1),abs(6*t.mean()-al-np.conj(ph)*be),5*6*abs(t).std()*se)
# column partition function
for N in (4,6,8):
    U2=U[:3000]; I=np.zeros((3000,3*N,3*N),complex)
    for t in range(N):
        u=np.eye(3)[None] if t<N-1 else -U2; k=(t+1)%N; I[:,3*t:3*t+3,3*k:3*k+3]+=u; I[:,3*k:3*k+3,3*t:3*t+3]-=np.conj(np.swapaxes(u,1,2))*np.ones((3000,1,1))
    dd=np.linalg.det(I).real; say('column of %d sites'%N,abs(dd-abs(np.linalg.det(np.eye(3)+U2))**2).max(),1e-10)
v=abs(np.linalg.det(np.eye(3)+U))**2; say('z(0) = 6',abs(v.mean()-6),5*v.std()*se)
print('RESULT formulas','PASS' if all(ok) else 'FAIL')
