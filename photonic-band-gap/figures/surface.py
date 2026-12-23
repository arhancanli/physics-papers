# picture of the level surfaces eps = level of a crystal in one cubic cell with an atom site at the corner (ray casting); not part of the proof
import sys,os,numpy as np
H=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,sys.argv[1] if len(sys.argv)>1 else os.path.join(H,'..','programs','program1'))
from pwlib import stars; from structs import S
from scipy.ndimage import map_coordinates,spline_filter
import matplotlib.image as mi
def field(nm,n=96):
    F=np.zeros((n,)*3,complex)
    for name,s in stars(27):
        q=''.join(map(str,name))
        if q in S[nm]:
            for g,v in s.items(): F[tuple(x%n for x in g)]+=S[nm][q]/1e4*v*np.exp(-1j*np.pi*sum(g)/4)   # atom site -(1,1,1)/8 moved to the origin
    return np.fft.ifftn(F).real*n**3
def render(nm,level,N=1100,ns=420):
    e=field(nm); print(nm,'part of the volume with eps >',level,': %.3f'%(e<1/level).mean(),'eps max %.3f'%(1/e.min())); n=len(e); c=spline_filter(e,order=3,mode='grid-wrap')
    f=lambda p:map_coordinates(c,p*n,order=3,mode='grid-wrap',prefilter=False)
    d=-np.array([1.,.42,.36]); d/=np.linalg.norm(d); up=np.array([0,0,1.])-d[2]*d; up/=np.linalg.norm(up); rt=np.cross(d,up); W=.80
    u,v=np.meshgrid(np.linspace(-W,W,N),np.linspace(W,-W,N)); o=.5+u.ravel()[:,None]*rt+v.ravel()[:,None]*up-3*d
    with np.errstate(divide='ignore'): t1=(0-o)/d; t2=(1-o)/d
    a=np.minimum(t1,t2).max(1); ax=np.minimum(t1,t2).argmax(1); b=np.maximum(t1,t2).min(1); hit=np.where(b>a+1e-6)[0]; img=np.ones((N*N,3)); o,a,b,ax=o[hit],a[hit],b[hit],ax[hit]
    pos=np.full(len(hit),np.nan); face=f((o+a[:,None]*d+1e-7*d).T)<1/level; pos[face]=a[face]; act=np.where(~face)[0]; st=(b-a)/ns
    for i in range(1,ns+1):
        t=a[act]+i*st[act]; z=f((o[act]+t[:,None]*d).T)<1/level; w=act[z]; pos[w]=t[z]; act=act[~z]
    ok=np.isfinite(pos); idx=np.where(ok&~face)[0]; lo,hi=pos[idx]-st[idx],pos[idx].copy()
    for _ in range(12):
        m=(lo+hi)/2; z=f((o[idx]+m[:,None]*d).T)<1/level; hi=np.where(z,m,hi); lo=np.where(z,lo,m)
    p=o[idx]+hi[:,None]*d; h=1e-3; g=np.stack([f((p+h*x).T)-f((p-h*x).T) for x in np.eye(3)],1); g/=np.linalg.norm(g,axis=1)[:,None]+1e-15
    lt=np.array([.75,-.15,.75]); lt/=np.linalg.norm(lt); sh=.30+.70*np.clip(g@lt,0,1); hv=lt-d; hv/=np.linalg.norm(hv); sp=.22*np.clip(g@hv,0,1)**40; fog=1-.35*(hi-a.min())/(b.max()-a.min())
    col=np.zeros((len(hit),3))+1; col[idx]=np.clip(np.array([.36,.55,.76])*(sh*fog)[:,None]+sp[:,None],0,1); col[face]=np.array([.80,.45,.33])*np.array([1.,.86,1.12])[ax[face]][:,None]; img[hit]=np.clip(col,0,1)
    img=img.reshape(N,N,3); q=lambda x:(int(round((N-1)*((x-.5)@rt+W)/(2*W))),int(round((N-1)*(W-(x-.5)@up)/(2*W))))
    for i in range(3):       # visible edges of the cell
        for s in np.ndindex(2,2):
            A=np.insert(np.array(s,float),i,0.); B=np.insert(np.array(s,float),i,1.); vis=sum(s) if True else 0
            if vis==0: continue
            x0,y0=q(A); x1,y1=q(B); m=max(abs(x1-x0),abs(y1-y0))+1
            for x,y in zip(np.linspace(x0,x1,m).round().astype(int),np.linspace(y0,y1,m).round().astype(int)): img[max(y-1,0):y+1,max(x-1,0):x+1]=.25
    k=2; M=N//k; return img[:M*k,:M*k].reshape(M,k,M,k,3).mean((1,3))
A=render('A',4.); B=render('B',4.); g=np.ones((A.shape[0],30,3)); mi.imsave(os.path.join(H,'surface.png'),np.concatenate([A,g,B],1),metadata={'Software':None})
