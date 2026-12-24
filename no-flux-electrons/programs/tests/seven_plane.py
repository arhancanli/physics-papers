# The pair magnet with alpha of block (II) on the 4 x 4 torus: [E(A)-E(0)]/K against M(A), for random fields, two tubes and the uniform field k = 2.
# M(A) from its semidefinite program: a feasible point is a lower bound, the barrier gives an upper bound.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla
L=4;n=16;al=.017722; rng=np.random.default_rng(1); st=[s for s in range(1<<n) if bin(s).count('1')==8]; ix=np.full(1<<n,-1); ix[st]=range(len(st)); st=np.array(st)
bonds=[(x+L*y,(x+1)%L+L*y) for y in range(L) for x in range(L)]+[(x+L*y,x+L*((y+1)%L)) for y in range(L) for x in range(L)]
dg=sum(2*al*((st>>a&1)-.5)*((st>>b&1)-.5) for a,b in bonds)
def H(A):
    r=[];c=[];v=[]
    for (a,b),t in zip(bonds,A):      # -(e^{iA} S+_a S-_b + hc)
        m=((st>>b&1)==1)&((st>>a&1)==0); s=st[m]; u=ix[s^(1<<a)^(1<<b)]; k=ix[s]; r+=[u,k];c+=[k,u];v+=[np.full(len(s),-np.exp(1j*t)),np.full(len(s),-np.exp(-1j*t))]
    return sp.csr_matrix((np.concatenate(v),(np.concatenate(r),np.concatenate(c))),shape=(len(st),)*2)+sp.diags(dg)
def lap(A):
    M=4*np.eye(n,dtype=complex)
    for (a,b),t in zip(bonds,A): M[a,b]-=np.exp(1j*t); M[b,a]-=np.exp(-1j*t)
    return M
def Mprog(A):
    D=lap(A); l0=np.linalg.eigvalsh(D)[0]
    if l0<1e-9: return 0.,0.
    w=np.full(n,l0/2); mu=1.
    while mu>1e-7:
        for _ in range(30):
            S=np.linalg.inv(D-np.diag(w)); g=1/mu-np.diag(S).real+1/w; h=abs(S)**2+np.diag(1/w**2); d=np.linalg.solve(h,g); st_=1.
            while (w+st_*d).min()<=0 or np.linalg.eigvalsh(D-np.diag(w+st_*d))[0]<=0: st_/=2
            w=w+st_*d*(1 if st_==1 else .9)
            if np.sqrt(abs(g@d))<1e-6: break
        mu/=4
    return w.sum(), w.sum()+2*n*mu*4
e0=sla.eigsh(H(np.zeros(32)),k=1,which='SA')[0][0]; print('E(0)/K',e0)
fields=[('random %.2f'%s,rng.uniform(-s,s,32)) for s in(.05,.2,.5,1,2,np.pi,np.pi,np.pi)]
tube=np.zeros(32); tube[bonds.index((1,2))]=0
for x in(0,1): tube[16+x+4*0]=np.pi       # flux pi through squares left and right of a cut: vortex pair
fields+=[('two pi tubes',tube)]
one=np.zeros(32); one[5]=.3; fields+=[('one bond .3',one)]
u=np.zeros(32); phi=2*np.pi*2/16
for y in range(4):
    for x in range(4): u[y*4+x]=-phi*y
    
for x in range(4): u[16+x+12]=phi*4*x
fields+=[('uniform k=2',u)]
mn=9
for nm,A in fields:
    e=sla.eigsh(H(A),k=1,which='SA')[0][0]; lo,up=Mprog(A); r=(e-e0)/up if up>0 else 0; mn=min(mn,r if up>0 else 9)
    print('%-14s dE/K %.5f  M(A) in [%.5f,%.5f]  dE/(K M) %.3f   a M-1/2 = %.4f'%(nm,e-e0,lo,up,r,3.4e-4*up-.5))
print('RESULT seven_plane: smallest dE/(K M) %.3f (Theorem 2.6 proves 3.4e-4)'%mn)
