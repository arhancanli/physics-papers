"""The constant in Proposition 6.4 on a ring of four blocks of one site (Appendix B), exact diagonalisation with all particle numbers.  Floating point, not used in the proofs.
usage: python ring4_constant.py       (about one minute)
Block: k=-U(n_up-1/2)(n_dn-1/2)+U/4 (attraction), kernel {empty, pair}, hopping lambda with closing sign (-1)^{L/2-1}=-1.  Then J_0=4/U.
To leading order in lambda the proposition says  lambda^2 J_0 * E_q * beta * (S1_q,S1_q) <= 1,  E_q=2(1-cos q), with the Duhamel two-point function (.,.) of the pair operator.
The ratio printed is the left side.  A ratio above 1/2 shows that the same bound with half the constant would be false.  Control: the wrong closing sign +1."""
import numpy as np
m=8; Dm=1<<m; c=[]
for j in range(m):
    A=np.zeros((Dm,Dm))
    for s in range(Dm):
        if s>>j&1: A[s^(1<<j),s]=(-1)**bin(s&((1<<j)-1)).count('1')
    c.append(A)
q=lambda x,s:2*x+s; I=np.eye(Dm); n=[a.T@a for a in c]
def run(lam,U,close):
    H=sum(-U*(n[q(x,0)]-I/2)@(n[q(x,1)]-I/2)+U/4*I for x in range(4))
    for x in range(4):
        s=close if x==3 else 1; y=(x+1)%4
        for sp in (0,1): t=c[q(x,sp)].T@c[q(y,sp)]; H=H-lam*s*(t+t.T)
    return np.linalg.eigh(H)
P=[c[q(x,1)]@c[q(x,0)] for x in range(4)]; S1=[(p+p.T)/2 for p in P]
res=[]
for close,name in ((-1,'closing sign -1 (as in the paper)'),(1,'control: wrong closing sign')):
    for U in (16.,32.,64.,256.,1024.):
        best=(0,); e,V=run(1.,U,close); e=e-e[0]; J=4/U
        for k,(co,E) in enumerate((([1,-1,1,-1],4.),([1,0,-1,0],2.))):
            v=np.array(co,float); v/=np.linalg.norm(v); A=V.T@sum(z*s for z,s in zip(v,S1))@V
            for tau in np.exp(np.linspace(np.log(.02),np.log(20),400)):
                b=1/(tau*J); r=np.exp(-b*e); Z=r.sum(); dE=e[:,None]-e[None,:]
                with np.errstate(divide='ignore',invalid='ignore'): W=np.where(abs(dE)*b>1e-9,(r[None,:]-r[:,None])/np.where(dE==0,1,dE),b*r[:,None])
                ratio=J*E*(A**2*W).sum()/Z
                if ratio>best[0]: best=(ratio,U,('pi','pi/2')[k],round(tau,3))
        print(name,'largest ratio %.4f at U/lambda=%g, q=%s, tau=%g'%best)
# exact pseudospin limits on the same ring: H=-J sum(S1S1+a S2S2-D S3S3), Ising end point a=D=0 has the largest ratio
s1=np.array([[0,1],[1,0]])/2; s2=np.array([[0,-1j],[1j,0]])/2; s3=np.diag([1,-1])/2
def op(M,x): 
    R=np.eye(1)
    for y in range(4): R=np.kron(R,M if y==x else np.eye(2))
    return R
for a,D in ((1,1),(1,.977),(1,0),(0,0)):
    H=-sum(op(s1,x)@op(s1,(x+1)%4)+a*op(s2,x)@op(s2,(x+1)%4)-D*op(s3,x)@op(s3,(x+1)%4) for x in range(4)); e,V=np.linalg.eigh(H); e-=e[0]; b_=(0,)
    for co,E,nm in (([1,-1,1,-1],4.,'pi'),([1,0,-1,0],2.,'pi/2')):
        v=np.array(co,float); v/=np.linalg.norm(v); A=abs(V.conj().T@sum(z*op(s1,x) for x,z in enumerate(v))@V)**2
        for tau in np.exp(np.linspace(np.log(.02),np.log(20),400)):
            b=1/tau; r=np.exp(-b*e); dE=e[:,None]-e[None,:]
            with np.errstate(divide='ignore',invalid='ignore'): W=np.where(abs(dE)*b>1e-9,(r[None,:]-r[:,None])/np.where(dE==0,1,dE),b*r[:,None])
            t=E*(A*W).sum()/r.sum()
            if t>b_[0]: b_=(t,nm,round(tau,3))
    print('spin limit a=%g Delta=%g: largest ratio %.4f at q=%s tau=%g'%((a,D)+b_))
print('END')
