# local elements: cell 0 = unit disk (r^m p(r^2)), cells j>=1 [1+(j-1)h,1+jh] for ztilde=sqrt(r) z ; complex modes m>=0 of a real function
import numpy as np
from numpy.polynomial import legendre as Lg
from scipy.special import eval_jacobi
class Rad:
    """radial basis on [-1,1]: [left value, left slope, bubbles i=2..nb+1, right value, right slope]; b_i''=normalised Legendre"""
    def __init__(s,nb,h,Nq):
        s.nb=nb;s.h=h;s.Nq=Nq;s.nP=nb+2; s.x,s.w=Lg.leggauss(Nq); hh=h/2; s.hh=hh; x=s.x
        pv=lambda c:(np.polyval(c,x),np.polyval(np.polyder(c),x),np.polyval(np.polyder(c,2),x))
        lv=np.array([1,0,-3,2.])/4; ls=np.array([1,-1,-1,1.])/4; rv=np.array([-1,0,3,2.])/4; rs=np.array([1,1,-1,-1.])/4; B=[pv(lv),pv(ls)]
        for i in range(2,nb+2):
            c=np.zeros(i+1); c[i]=np.sqrt((2*i+1)/2); d1=Lg.legint(c,lbnd=-1); d0=Lg.legint(d1,lbnd=-1); B.append((Lg.legval(x,d0),Lg.legval(x,d1),Lg.legval(x,c)))
        B+=[pv(rv),pv(rs)]; s.B0=np.array([b[0] for b in B])*hh**1.5; s.B1=np.array([b[1] for b in B])*hh**.5; s.B2=np.array([b[2] for b in B])*hh**-.5
        s.LP=np.array([Lg.legval(x,np.eye(s.nP)[i])*np.sqrt((2*i+1)/2) for i in range(s.nP)])/np.sqrt(hh); s.wq=s.w*hh
    # nodal scaling: value V=ztilde/hh^1.5, slope S=ztilde'/hh^.5
class Disk0:
    def __init__(s,D0,M,h,Nq):
        s.D0=D0;s.M=M; y,w=Lg.leggauss(Nq); s.t=(y+1)/2; s.w=w/4; s.r=np.sqrt(s.t); s.hh=h/2; x01=2*s.t-1; t=s.t
        s.q=[];s.l=[];s.Z=[];s.nrm=[]
        for m in range(M+1):
            nbb=s.nbb(m); Q=[];L=[];nr=[]
            for i in range(nbb):
                J=lambda d: eval_jacobi(i-d,4+d,m+d,x01)*np.prod([float(i+4+m+1+l) for l in range(d)]) if i-d>=0 else 0*t
                f0,f1,f2=J(0),J(1),J(2); g0,g1,g2=(1-t)**2,-2*(1-t),2+0*t; q0=g0*f0;q1=g1*f0+g0*f1;q2=g2*f0+2*g1*f1+g0*f2; l=4*(t*q2+(m+1)*q1)*s.r**m; n=1/np.sqrt((s.w*l*l).sum()); Q.append(q0*s.r**m*n);L.append(l*n);nr.append(n)
            for V,S in((s.hh**1.5,0.),(0.,s.hh**.5)):
                be=(S-V/2-m*V)/2; Q.append((V+be*(t-1))*s.r**m); L.append(4*(m+1)*be*s.r**m)
            s.q.append(np.array(Q)); s.l.append(np.array(L)); s.nrm.append(np.array(nr))
            s.Z.append(np.array([np.sqrt(2*(m+2*i+1))*s.r**m*eval_jacobi(i,0,m,x01) for i in range(nbb+1)]))
    def nbb(s,m): return max(2,(s.D0-m)//2)
def fnl(u,v,p): a,b,e=p; return u*(1-u)*(u-(v+b)/a)/e
def fu(u,v,p): a,b,e=p; return ((1-2*u)*(u-(v+b)/a)+u*(1-u))/e
def fv(u,v,p): a,b,e=p; return -u*(1-u)/(a*e)
