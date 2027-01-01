# Third program: closed core in a rectangular box with a plain winding of constant current density on a rounded rectangular post (an explicit design, so an upper bound up to the grid error).
# The core at constant mu is a resistor network: one eighth of the box, potential 1 on the middle plane of the post, 0 on the middle plane of the outer walls.  C1 = 1/(2 G).  g^2 = (P0+pi w)/(h w) C1.
import numpy as np, sys, resource, scipy.sparse as sp, scipy.sparse.linalg as sl
from scipy.optimize import minimize
pi=np.pi
def C1(inpost,inring,yoke,a,b,zs,n):       # fractions of core: inpost(x,y), ring(x,y) below, yoke(x,y) above; zs=(h/2,H/2)
    nx,ny,nz=n;dx=a/2/nx;dy=b/2/ny;x=(np.arange(nx)+.5)*dx;y=(np.arange(ny)+.5)*dy;n1=max(2,int(round(nz*.55)));n2=nz-n1;dz=np.r_[np.full(n1,zs[0]/n1),np.full(n2,(zs[1]-zs[0])/n2)]
    Xx,Yy=np.meshgrid(x,y,indexing='ij');po=inpost(Xx,Yy,dx);lo=inring(Xx,Yy,dx);up=yoke(Xx,Yy,dx);s=np.concatenate([np.repeat(lo[:,:,None],n1,2),np.repeat(up[:,:,None],n2,2)],2)
    N=s.size;idx=np.arange(N).reshape(s.shape);hm=lambda p,q:2*p*q/np.maximum(p+q,1e-12)
    gx=hm(s[:-1],s[1:])*(dy*dz/dx);gy=hm(s[:,:-1],s[:,1:])*(dx*dz/dy);t=dz/2;gz=dx*dy*s[:,:,:-1]*s[:,:,1:]/np.maximum(s[:,:,1:]*t[:-1]+s[:,:,:-1]*t[1:],1e-12)
    i=np.concatenate([idx[:-1].ravel(),idx[:,:-1].ravel(),idx[:,:,:-1].ravel()]);j=np.concatenate([idx[1:].ravel(),idx[:,1:].ravel(),idx[:,:,1:].ravel()]);c=np.concatenate([gx.ravel(),gy.ravel(),gz.ravel()])
    K=sp.csr_matrix((np.r_[-c,-c],(np.r_[i,j],np.r_[j,i])),shape=(N,N));g0=np.zeros(s.shape);g0[:,:,0]=s[:,:,0]*dx*dy/(dz[0]/2);d=np.bincount(i,c,N)+np.bincount(j,c,N)+g0.ravel()
    dead=d<1e-9*d.max();d[dead]=d.max();K=K+sp.diags(d);rhs=(g0[:,:,0]*po);R=np.zeros(s.shape);R[:,:,0]=rhs;v,_=sl.cg(K,R.ravel(),rtol=1e-7,maxiter=4000,M=sp.diags(1/d));return 1/(2*(rhs*(1-v.reshape(s.shape)[:,:,0])).sum())
ins=lambda d,dx:np.clip(.5-d/dx,0,1)
def rr(px,py,q):                           # signed distance to a rounded rectangle px x py with corner radius q
    return lambda x,y:np.hypot(np.maximum(x-px/2+q,0),np.maximum(y-py/2+q,0))+np.minimum(np.maximum(x-px/2+q,y-py/2+q),0)-q
def box(a,b,H,p,n):                        # p: px,py,corner radius (share of the smaller side/2), w, h
    px,py,k,w,h=p;q=k*min(px,py)/2;d=rr(px,py,q);post=lambda x,y,e:(d(x,y)<w/2)*1.;ring=lambda x,y,e:1-(ins(d(x,y)-w,e)-ins(d(x,y),e));c=C1(post,ring,lambda x,y,e:1+0*x,a,b,(h/2,H/2),n);P0=2*(px+py)-(8-2*pi)*q
    return np.sqrt((P0+pi*w)/(h*w)*c)
def best(a,b,H):                          # searches from four starting points on 20^3 cells, the best one searched again; values on 24^3, 36^3, 48^3 cells
    V=(a*b*H)**(1/3)
    def cost(u,n=(20,20,20)):
        px,py,k,w,h=u[0]*a,u[1]*b,u[2],u[3]*min(a,b),u[4]*H
        if min(u)<.03 or k>1 or px+2*w>.95*a or py+2*w>.95*b or h>.95*H: return 99
        return box(a,b,H,(px,py,k,w,h),n)*V
    st=[minimize(cost,s,method='Nelder-Mead',options=dict(maxiter=260,xatol=2e-3,fatol=5e-4)) for s in ([.42,.42,.8,.2,.6],[.35,.45,.6,.25,.55],[.3,.3,.95,.3,.6],[.4,.4,.6,.16,.6])];u=min((q.fun,list(q.x)) for q in st)[1]
    u=minimize(cost,u,method='Nelder-Mead',options=dict(maxiter=260,xatol=2e-3,fatol=5e-4)).x
    p=(u[0]*a,u[1]*b,u[2],u[3]*min(a,b),u[4]*H);f=[box(a,b,H,p,(m,m,m))*V for m in (24,36,48)];return f,p
def real(nm,a,dep,H,h,E,F,le,Ae,dpost,leg):  # E-type core with round post: outer legs |x|<a/2, |y|<dep/2, outside the circle E
    D=dep;post=lambda x,y,e:(np.hypot(x,y)<(E+F)/4)*1.
    low=lambda x,y,e:np.clip(ins(np.hypot(x,y)-F/2,e)+ins(E/2-np.hypot(x,y),e)*ins(y-D/2,e),0,1);yo=lambda x,y,e:np.maximum(ins(y-D/2,e),ins(np.hypot(x,y)-F/2,e));W=h*(E-F)/2;MLT=pi*(E+F)/2
    c=[C1(post,low,yo,a,max(D,F)*1.0,(h/2,H/2),(m,m,m)) for m in (32,48)];print('%s field: C1 %.4f %.4f g %.2f /cm | catalogue C1 %.4f g %.2f /cm'%(nm,*c,10*np.sqrt(MLT/W*c[1]),le/Ae,10*np.sqrt(MLT/W*le/Ae)),flush=True)
def plane(nm,A,H,C,M,F,h,le,Ae):            # planar E pair: plane field in the printed sizes (depth C, window M x h, post F)
    c=[C1(lambda x,y,e:(x<F/2+M/2)*1.,lambda x,y,e:np.clip(ins(x-F/2,e)+ins(F/2+M-x,e),0,1),lambda x,y,e:1+0*x,A,C,(h/2,H/2),(m,1,m)) for m in (60,120)];print('%s plane field: C1 %.4f %.4f | catalogue C1 %.4f | g lower by %.1f per cent'%(nm,*c,le/Ae,100*(1-np.sqrt(c[1]*Ae/le))),flush=True)
if __name__=='__main__':
    d=lambda x,y:np.hypot(x,y)-11.3/2;R=25.5/2;w=(21.6-11.3)/2    # the round pot core of pot2d.py again, in the cube grid
    c=[C1(lambda x,y,e:(d(x,y)<w/2)*1.,lambda x,y,e:ins(np.hypot(x,y)-R,e)*(1-(ins(d(x,y)-w,e)-ins(d(x,y),e))),lambda x,y,e:ins(np.hypot(x,y)-R,e),25.5,25.5,(5.5,8.05),(m,m,m)) for m in (32,48)];print('Pot 26/16 in the cube grid: C1 %.4f %.4f'%tuple(c),flush=True)
    for q in (('ETD 29',29.8,9.5,31.6,22.0,22.7,9.5,72.0,76.0,0,0),('ETD 49',48.7,16.4,49.4,36.2,37.0,16.4,114,211,0,0),('ETD 59',59.8,21.65,62.0,44.2,44.7,21.65,139,368,0,0)): real(*q)   # core constant from the field against the printed one
    for q in (('Planar E 38',38.1,16.52,25.4,11.43,7.62,8.9,52.4,194),('Planar E 43',43.2,17.02,27.9,13.46,8.13,8.38,57.5,227),('Planar E 64',64.0,20.4,50.8,21.8,10.16,10.06,80.2,516)): plane(*q)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
