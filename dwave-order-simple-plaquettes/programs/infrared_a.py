"""Order of the magnet of pairs, program 1: upper sums over cells, double precision with pad 1e-9; all inequalities one-sided.
equal N:            couplings (1,1,1), every 0<=D_a<=1: m^2 >= 2/(1+s)[s/4+min_{t^2>=r}(t^2-t I(s))-tau W(s)], r=(1/4-tau log2/3)/3 ; s = 9/20
layers N J1 J2 F:   couplings (1,1,j), boxes of j with ratio F, every 0<=D_a<=1; prints the weights that infrared_b.py uses"""
import sys, numpy as np
from math import pi,sqrt,log
def cells(n):
    d=pi/n; lo=np.arange(n)*d; hi=lo+d; return d,np.cos(lo),np.cos(hi)      # on a cell cos lies in [ch,cl]
def Kup(cl,ch): return np.maximum(2*(1+cl),1-ch)                              # K(c)=max(2(1+c),1-c), convex: maximum at an end
def sums(n,s,w,x,j1,j2):
    """upper bound of I=int f*.5*sqrt(C/E) linearised at x=(rx,rz): returns (const, vx, vz) with I <= const+vx rx+vz rz for all rx,rz>=0 and all j in [j1,j2]
    f=(s+cx+cy+w cz)_+, C=rx(Kx+Ky)+j rz Kz , E=(1-cx)+(1-cy)+j(1-cz); .5 sqrt(C/E) <= (C/E)/(4 k)+k/4, k(p) free >0"""
    d,cl,ch=cells(n); K=Kup(cl,ch); a=1-cl; vx=vz=c0=0.; wt1=(d/pi)**3
    cx,cy=np.meshgrid(cl,cl,indexing='ij'); kx,ky=np.meshgrid(K,K,indexing='ij'); ax,ay=np.meshgrid(a,a,indexing='ij'); up=np.triu(np.ones((n,n)))*2-np.eye(n)
    for iz in range(n):
        f=np.maximum(s+cx+cy+w*cl[iz],0)*up; E=ax+ay+j1*a[iz]
        if iz==0: E[0,0]=1.                                                     # cell at the origin separately
        C1=kx+ky; C2=j2*K[iz]; k=np.sqrt((x[0]*C1+x[1]*C2)/E); g=f*wt1
        if iz==0: g=g.copy(); g[0,0]=0
        vx+=np.sum(g*C1/E/(4*k)); vz+=np.sum(g*C2/E/(4*k)); c0+=np.sum(g*k)/4
    # origin cell: 1-cos p >= (p^2/2)(1-d^2/12); E >= e0|p|^2, e0=min(1,j1)/2*(1-d^2/12); int over cube of 1/|p| <= int over ball octant of radius sqrt(3)d = (pi/2)*(3 d^2)/2
    e0=min(1,j1)/2*(1-d*d/12); f0=(s+2+w); Cm=x[0]*8+x[1]*j2*4; k0=sqrt(Cm/e0)                      # k(p)=k0/|p| there
    J=(pi/2)*(3*d*d)/2/pi**3
    vx+=f0*8/e0/(4*k0)*J; vz+=f0*j2*4/e0/(4*k0)*J; c0+=f0*k0/4*J
    return tuple(t*(1+1e-9) for t in (c0,vx,vz))
def W(n,s):                          # int (s+gamma)_+ /(6(1-gamma))
    d,cl,ch=cells(n); t=0.; cx,cy=np.meshgrid(cl,cl,indexing='ij')
    for iz in range(n):
        f=np.maximum(s+(cx+cy+cl[iz])/3,0); E=2*(3-cx-cy-cl[iz]); 
        if iz==0: f=f.copy(); f[0,0]=0; E[0,0]=1
        t+=np.sum(f/E)*(d/pi)**3
    e0=(1-d*d/12); return (t+(1+s)/e0*(pi/2)*sqrt(3)*d/pi**3)*(1+1e-9)
def boundB(n,s,w,x,j1,j2,full=0):    # lower bound of 2 g_0/V = m^2 for all j in [j1,j2]
    c0,vx,vz=sums(n,s,w,x,j1,j2)
    # g0/V (s+2+w) >= s/4-c0+sx rx+sz rz ; region (contains the true one for all j in the box): 0<=rx,rz<=1/4, 2 rx+j2 rz >= (2+j1)/12 ; vertices
    sx,sz=2-vx,w-vz; R=(2+j1)/12; q=.25; P=[(a,b) for a in (0,q) for b in (0,q) if 2*a+j2*b>=R]
    for a in (0,q):
        b=(R-2*a)/j2
        if 0<=b<=q: P.append((a,b))
        b=(R-j2*a)/2
        if 0<=b<=q: P.append((b,a))
    m=min(sx*a+sz*b for a,b in P); return 2*((s/4-c0+m)-1e-9)/(s+2+w)
if __name__=='__main__':
    n=int(sys.argv[2])
    if sys.argv[1]=='equal':
        s=.45; c0,vx,vz=sums(n,3*s,1.,(1/12,1/12),1.,1.); I=(c0+(vx+vz)/12)/3*sqrt(12); w0=W(n,s)              # weights (1,1,1), sigma = 3s
        f=lambda tau:2/(1+s)*(s/4+min(t*t-t*I for t in (max(sqrt((.25-tau*log(2)/3)/3),I/2),))-tau*w0)-1e-9
        print('I(9/20) <= %.5f, W(9/20) <= %.5f ; m^2 >= %.5f at T=0, %.5f at tau=1/20'%(I,w0,f(0),f(.05))); assert f(0)>.037 and f(.05)>.022; print('RESULT EQUAL OK')
    else:
        from scipy.optimize import minimize
        j,jend,fac=map(float,sys.argv[3:6]); p=np.array([1.5,1.,.08,.08]); worst=9;cnt=0
        while j<jend-1e-12:
            j2=min(j*fac,jend); m=max(24,min(48,n//8))
            o=minimize(lambda q:-boundB(m,abs(q[0]),abs(q[1]),(abs(q[2])+1e-6,abs(q[3])+1e-6),j,j2) ,p,method='Nelder-Mead',options=dict(maxiter=160,xatol=1e-3,fatol=1e-5))
            p=np.abs(o.x)+1e-6; q=[float('%.5f'%t) for t in p]; b=boundB(n,q[0],q[1],(q[2],q[3]),j,j2); print('j in [%.6f,%.6f] weights s=%.5f w=%.5f x=(%.5f,%.5f): m^2 >= %.5f'%(j,j2,*q,b),flush=True)
            if not b>0: raise SystemExit('NOT PROVED at j = %.5f'%j)
            worst=min(worst,b);cnt+=1;j=j2
        print('RESULT LAYERS OK: %d boxes for j in [%s, %s], smallest bound %.5f'%(cnt,sys.argv[3],sys.argv[4],worst))
