# finite electrodes: (1) uniform round film, four equal electrodes on the rim; (2) electrodes at the ends of arms, any film in the middle with r >= 1
import numpy as np, scipy.sparse as sp; from common import *
def disc(deg,N=20):                             # electrodes of full angle deg centred at 0, 90, 180, 270 degrees; current density expanded with the edge singularity
    a=np.radians(deg)/2; t=(np.arange(2*N)+.5)*np.pi/(2*N); T=np.cos(np.outer(np.arange(N),t)); c=np.arange(4)*np.pi/2; A=np.zeros((4*N,4*N)); dt=np.pi/(2*N)
    for p in range(4):
        for q in range(4):
            d=c[p]-c[q]+a*(np.cos(t)[:,None]-np.cos(t)[None]); 
            if p==q: z=abs(d)<1e-9; x=np.where(z,1,d); k=np.where(z,0,np.log(np.abs(2*np.sin(x/2)/x))); B=-(T@k@T.T)*dt*dt*4/np.pi**2; n=np.arange(N); g=np.where(n==0,-np.log(a/2)*4.0,2/np.maximum(n,1)); B+=np.diag(g)
            else: B=-(T@np.log(np.abs(2*np.sin(d/2)))@T.T)*dt*dt*4/np.pi**2
            A[p*N:(p+1)*N,q*N:(q+1)*N]=B/np.pi
    # unknown coefficients x (density = sum x_n cos(nt)/sin t, weights scaled by 2/pi), potential constant on every electrode
    M=np.zeros((4*N+5,4*N+5)); M[:4*N,:4*N]=A
    for p in range(4): M[p*N:(p+1)*N,4*N+p]=-T.sum(1)*dt*2/np.pi; M[4*N+p,p*N]=2
    M[4*N:4*N+4,4*N+4]=1; M[4*N+4,4*N:4*N+4]=1
    def v(i,j): b=np.zeros(4*N+5); b[4*N+i]+=1; b[4*N+j]-=1; return np.linalg.lstsq(M,b,rcond=None)[0][4*N:4*N+4]
    x,y=v(0,1),v(1,2); return x[3]-x[2],y[0]-y[3]
print('uniform round film, electrodes on the rim: degrees, reading below the point-contact value in per cent, estimate 4 (angle/2)^2/(16 ln 2)'); ok=True
for g in (5,10,20,45): R=disc(g); e=1-R[0]/LN2PI; f=4*(np.radians(g)/2)**2/(16*np.log(2)); print('  %2d  %.3f  %.3f'%(g,100*e,100*f)); ok&=abs(R[0]-R[1])<1e-9 and abs(e/f-1)<.12
rng=np.random.default_rng(4); nc,w,L=24,8,20; N=nc+2*L; lo,hi=L,L+nc; m0=(N-w)//2; m1=m0+w
def plus(S,l):                                  # S = three nc x nc arrays; arms of length l cells, width w, sheet resistance 1
    Q=[np.zeros((N,N)) for _ in range(3)]
    for q,s in zip(Q,S): q[lo:hi,lo:hi]=s
    for q in Q[:2]: q[lo-l:lo,m0:m1]=1; q[hi:hi+l,m0:m1]=1; q[m0:m1,lo-l:lo]=1; q[m0:m1,hi:hi+l]=1
    A,g=square(*Q); lab=np.arange(g.size); ends=[g[lo-l,m0:m1+1],g[m0:m1+1,lo-l],g[hi+l,m0:m1+1],g[m0:m1+1,hi+l]]
    for e in ends: lab[e]=e[0]
    use=np.unique(lab[np.unique(sp.coo_matrix(A!=0).nonzero()[0])]); pos=np.full(g.size,-1); pos[use]=np.arange(len(use)); act=pos[lab]>=0; i=np.arange(g.size)[act]
    B=sp.csc_matrix((np.ones(len(i)),(i,pos[lab[i]])),shape=(g.size,len(use))); return readings(sp.csc_matrix(B.T@A@B),[pos[e[0]] for e in ends])
ls=(0,4,8,12); dev=dict.fromkeys(ls,0); top=dict.fromkeys(ls+(L,),0)
for i in range(80):
    s=patches(rng,nc,rng.uniform(.3,4)); s/=s.max(); a=patches(rng,nc,.4).clip(1/3,3) if i%2 else 1+0*s; S=[s*a,s/a,0*s]
    if i==0: S=[np.ones((nc,nc)),np.ones((nc,nc)),np.zeros((nc,nc))]
    F=plus(S,L); top[L]=max(top[L],total(*F,1))
    for l in ls: R=plus(S,l); dev[l]=max(dev[l],abs(R[0]-F[0]),abs(R[1]-F[1])); top[l]=max(top[l],total(*R,1))
print('electrodes across arms, 80 films with r >= 1: length/width, largest change of a reading against long arms, proved bound for four arms, largest sum')
for l in ls[1:]: t=np.exp(-2*np.pi*l/w); b=64/np.pi*t/(1-t)**2; print('  %.1f  %.2e  %.2e  %.5f'%(l/w,dev[l],b,top[l])); ok&=dev[l]<b and top[l]<1.0015+4*b
print('proved bound for four arms at length/width 2, 2.5, 3:',*['%.3e'%(64/np.pi*t/(1-t)**2) for t in np.exp(-2*np.pi*np.array([2,2.5,3]))])
print('long arms: largest sum %.5f; control that must fail, no arms at all: change %.3f, largest sum %.4f'%(top[L],dev[0],top[0])); ok&=top[L]<1.0015 and top[0]>1.01; print('arms.py','PASSED' if ok else 'FAILED')
