# Lemma 4.2 (labels) with its true gradient term, ring of 4 rotors, slabs of 2 sites, all angles on a grid.
# Control: without the gradient term and with 0.3 of the cost the inequality must fail.
import numpy as np, scipy.sparse.linalg as sl
n=20; ax=2*np.pi*np.arange(n)/n; k=np.fft.fftfreq(n,1/n)
T=np.meshgrid(ax,ax,ax,indexing='ij'); th=list(T)+[0*T[0]]
K=np.meshgrid(k,k,k,indexing='ij'); K2=sum(x*x for x in K)+(sum(K))**2
u=[np.exp(1j*t) for t in th]; J=1.; l=2; M=4
D=2-2*np.cos(2*np.pi*np.arange(1,4)/4); I=np.sum(D**-.5)/4
def run(U,a1,a2,nu,t,mu,grad=1.,cost=1.):
    V=-J*sum(np.cos(th[(x+1)%4]-th[x]) for x in range(4)); r=U/2/J; beta=np.sqrt(r)*I*cost
    def op(W):
        f=lambda v:(np.fft.ifftn(U/2*K2*np.fft.fftn(v.reshape(n,n,n)))+W*v.reshape(n,n,n)).ravel()
        A=sl.LinearOperator((n**3,)*2,matvec=f,dtype=complex)
        return sl.eigsh(A,k=1,which='SA',tol=1e-9,maxiter=5000)[0][0]
    E=op(V); Gam=2*2.  # lambda=4 sin^2(pi/4)=2, |B|=2
    rest=np.ones((n,)*3); Mhat=0
    for j in range(4):
        a=(u[j]+u[(j+1)%4])/2; m=abs(a); c=np.clip((m-a1)/(a2-a1),0,1); phi=np.pi/2*np.exp(-nu*c)
        g=J*Gam*t*mu*((1-t/2)/(1+mu)*(1-m**2)-beta)
        g2=sum((np.real(np.conj(a)*1j*u[x])/2/np.maximum(m,1e-9))**2 for x in (j,(j+1)%4))
        dphi=phi**2*(nu/(a2-a1))**2*g2*((m>a1)&(m<a2))
        Mhat=Mhat+rest*(np.sin(phi)**2*g-grad*U/2*dphi); rest=rest*np.cos(phi)**2
    return op(V-Mhat)-E, float(Mhat.max())
w=9
for U in (.1,.4,1.):
    for a1,a2,nu in ((.3,.8,1.5),(.5,.9,3.),(.2,.6,.8)):
        for t,mu in ((.5,.4),(1.,1.5)):
            v,mx=run(U,a1,a2,nu,t,mu); w=min(w,v)
ctl=min(run(1.,.5,.9,3.,1.,1.5,0.,.3)[0],run(.4,.5,.9,3.,1.,1.5,0.,.3)[0])
print('labels min slack %.5f control %.5f'%(w,ctl)); print('RESULT','PASS' if w>-1e-7 and ctl<0 else 'CHECK')
