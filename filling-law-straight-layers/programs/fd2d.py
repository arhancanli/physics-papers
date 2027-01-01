"""Two-dimensional check: pores that touch the store everywhere, constant U, quasi-steady potential, stores filled strip by strip (event driven). k=rho=U=1.
Cell: width w (mirror sides), depth 2d. Cell types: 0 pore, n>0 store unit n. An unfilled store holds potential 1 at its face, a full one is a wall."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, sys
def run(t,dx,dy,cap):
    nx,ny=t.shape; idx=-np.ones(t.shape,int); P=np.argwhere(t==0); idx[t==0]=np.arange(len(P)); n=len(P)
    A=[];F=[]   # links pore-pore, pore-store
    for ax,(g,) in ((0,(dy/dx,)),(1,(dx/dy,))):
        a=t[:-1] if ax==0 else t[:,:-1]; b=t[1:] if ax==0 else t[:,1:]; ia=idx[:-1] if ax==0 else idx[:,:-1]; ib=idx[1:] if ax==0 else idx[:,1:]
        q=(a==0)&(b==0); A.append((ia[q],ib[q],np.full(q.sum(),g)))
        for p,s,i in ((a,b,ia),(b,a,ib)):
            q=(p==0)&(s>0); F.append((i[q],s[q],np.full(q.sum(),2*g)))
    i=np.concatenate([a[0] for a in A]); j=np.concatenate([a[1] for a in A]); g=np.concatenate([a[2] for a in A])
    fi=np.concatenate([a[0] for a in F]); fs=np.concatenate([a[1] for a in F]); fg=np.concatenate([a[2] for a in F])
    e=idx[0][t[0]==0]; D0=np.zeros(n); D0[e]=2*dy/dx
    L=sp.coo_matrix((np.r_[-g,-g],(np.r_[i,j],np.r_[j,i])),(n,n)).tocsc(); base=np.bincount(i,g,n)+np.bincount(j,g,n)+D0
    left=cap.copy(); left[0]=0; T=0.; Q=0.; log=[]
    while left.max()>1e-12:
        on=left[fs]>1e-12
        if not on.any(): return None
        dg=np.bincount(fi[on],fg[on],n); phi=sl.spsolve(L+sp.diags(base+dg+1e-13),dg); fl=np.bincount(fs[on],fg[on]*(1-phi[fi[on]]),len(cap)); fl=np.maximum(fl,0)
        r=np.where((left>1e-12)&(fl>1e-15),left/np.maximum(fl,1e-15),np.inf); dt=r.min()*1.0001
        T+=dt; left=np.maximum(left-fl*dt,0); Q=cap.sum()-left.sum(); log.append((T,Q))
    return T,Q,np.array(log)
def cell(w,wall,nx=80,ny=60,d=.7320508,tubes2=True):
    dx=2*d/nx; dy=w/ny; t=np.zeros((nx,ny),int); cap=[0.]
    def unit(mask): cap.append(mask.sum()*dx*dy); t[mask]=len(cap)-1
    h=ny//2; a1=int(round(.134*ny)); hw=2 if wall else 0
    for ix in range(nx):
        m=np.zeros_like(t,bool)
        if ix<nx//2 and tubes2:
            m[ix,:h-hw]=True; unit(m)
            if wall: m[:]=False; m[ix,h-hw+a1:h+a1]=True; unit(m)
        else: m[ix,:h]=True; unit(m)
    if wall and tubes2:    # end wall of the short tube, one strip per row
        for iy in range(h,h-hw+a1):
            m=np.zeros_like(t,bool); m[nx//2,iy]=True; unit(m)
    return t,dx,dy,np.array(cap)
if __name__=="__main__":
    t,dx,dy,c=cell(.1,False,tubes2=False); T,Q,_=run(t,dx,dy,c); print("plain layers, width .1: Q^2/(k rho U T)/width^2 = %.4f (exact 1/2)"%(Q*Q/T/.01),flush=True)
    for w in (.05,.1,.2,.4,.8):
        r=[]
        for wall in (True,False):
            t,dx,dy,c=cell(w,wall); T,Q,_=run(t,dx,dy,c); r.append(Q*Q/T/w**2)
        print("cell width/depth %.3f: with one thin store wall %.4f, wall removed %.4f; limit with one wall 4-2sqrt3=%.4f, ceiling %.4f"%(w/1.464,*r,4-2*3**.5,np.pi**2/16),flush=True)
    print("CONTROL: depth in the conductances cut to a third, stores unchanged; must exceed the ceiling:",end=" "); t,dx,dy,c=cell(.1,False,tubes2=False); T,Q,_=run(t,dx/3,dy,c); print("%.3f"%(Q*Q/T/.01), Q*Q/T/.01>np.pi**2/16)
