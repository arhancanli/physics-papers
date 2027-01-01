"""Exact modes of the sphere and of the round pipe against every formula of the paper. Lengths in units of the radius, Z0 = 376.730313 ohm.
A line with the word control must NOT agree."""
import numpy as np
from scipy.special import jv,yv,jn_zeros,jnp_zeros,spherical_jn
from scipy.optimize import brentq
bad=[]
def need(ok,what):
    if not ok: bad.append(what); print('FAILED:',what)
def end():
    print('all tests of this program passed' if not bad else 'TESTS FAILED: %d'%len(bad)); raise SystemExit(bool(bad))
Z0=376.730313668; g,w=np.polynomial.legendre.leggauss(80); J=spherical_jn
def q(a,b): return a+(b-a)*(g+1)/2,w*(b-a)/2
r,wr=q(0,1); t,wt=q(0,np.pi); S,T=np.meshgrid(r,t,indexing='ij'); dV=np.outer(wr*r*r,wt*np.sin(t))*2*np.pi; dS=wt*np.sin(t)*2*np.pi
def sphere(kind):
    k=brentq(lambda x:J(1,x),4,5) if kind=='TE' else brentq(lambda x:J(1,x)+x*J(1,x,True),2,3.5)
    f=lambda s:(2*J(1,k*s)*np.cos(t)/(k*s),-(J(1,k*s)+k*s*J(1,k*s,True))*np.sin(t)/(k*s),J(1,k*s)*np.sin(t))   # radial, polar part of one field; azimuthal part of the other
    A=[np.array([f(s)[i] for s in r]) for i in range(3)]; a=f(1.); two=A[0]**2+A[1]**2; one=A[2]**2
    br,bt,e2=(A[0]**2,A[1]**2,one) if kind=='TE' else (0*one,one,two); b2s,e2s=(a[1]**2,a[2]**2+0*a[0]) if kind=='TE' else (a[2]**2,a[0]**2)
    return k,br,bt,e2,b2s,e2s
for kind in ('TE','TM'):
    k,br,bt,e2,b2s,e2s=sphere(kind); W=(dV*(br+bt)).sum(); H=(dS*b2s).sum(); E=(dS*e2s).sum()
    print('sphere %s011  k %.5f  int e2/int b2 %.9f  identity (H-E)/(2W) %.9f  %s  G %.2f ohm  share of ceiling A %.5f'%(kind,k,(dV*e2).sum()/W,(H-E)/2/W,'(no electric field on the wall)' if kind=='TE' else 'control (H+E)/(2W) %.4f'%((H+E)/2/W),Z0*k*W/H,2*W/H))
    need(abs((H-E)/2/W-1)<1e-9,'first identity'); need(kind=='TE' or abs((H+E)/2/W-1)>.1,'control'); need(abs(2*W/H-(1 if kind=='TE' else .73432))<1e-5,'share of the sphere')
    a=2**.5*k; p=-(np.cos(a*S)-np.cos(a)); p1=a*np.sin(a*S); p2=a*a*np.cos(a*S); base=(dV*(br*(2*p1/S-p2)+bt*p2)).sum(); x=(2*k*k*dV*p*(br+bt-e2)).sum()
    print('   second identity: wall %.9f volume %.9f control (last term reversed) %.4f'%(a*np.sin(a)*H,base+x,base-x)); need(abs(a*np.sin(a)*H-base-x)<1e-8<abs(a*np.sin(a)*H-base+x),'second identity')
k=jn_zeros(0,1)[0]; Lp=1.3; z,wz=q(-Lp/2,Lp/2); X,Z=np.meshgrid(r,z,indexing='ij'); dv=np.outer(wr*r,wz)*2*np.pi; s=np.hypot(X,Z); a=2**.5*k; b2=jv(1,k*X)**2; e2=jv(0,k*X)**2
d=lambda s:a*np.sin(a*s)/s; side=(wz*d(np.hypot(1,z))).sum()*2*np.pi*jv(1,k)**2; lid=2*(wr*r*d(np.hypot(r,Lp/2))*jv(1,k*r)**2).sum()*2*np.pi*Lp/2; c=np.cos(a*np.hypot(1,Lp/2)); x=(2*k*k*dv*(c-np.cos(a*s))*(b2-e2)).sum(); base=(dv*b2*a*a*np.cos(a*s)).sum()
print('pipe TM010, second identity: wall %.9f volume %.9f control %.4f'%(side+lid,base+x,base-x)); need(abs(side+lid-base-x)<1e-8<abs(side+lid-base+x),'second identity, pipe')
def pipeTM(u,L,p):        # b runs around the axis
    h=np.pi*p/L; k=np.hypot(u,h); c=(L if p==0 else L/2); I=(wr*r*jv(1,u*r)**2).sum(); return k,c*I/(c*jv(1,u)**2+2*I)
for L in (2.,.7,5.):
    for p in (0,1,3):
        k,y=pipeTM(jn_zeros(0,1)[0],L,p); print('pipe TM01%d L=%.1f  int b2/wall b2 %.9f  formula 1/(2/Rc+%d/L) %.9f'%(p,L,y,4 if p else 2,1/(2+(4 if p else 2)/L)),'' if p else ' control 1/(2/Rc+4/L) %.4f'%(1/(2+4/L))); need(abs(y*(2+(4 if p else 2)/L)-1)<1e-9,'ceiling C reached by the empty pipe'); need(p>0 or y>1/(2+4/L),'control: 4/L is wrong for p=0')
k,y=pipeTM(jn_zeros(0,1)[0],2.,0); print('pipe TM010 L=2Rc: G %.2f ohm share of ceiling A %.5f'%(Z0*k*y,2*y))
def TE011(L):
    u=jn_zeros(1,1)[0]; h=np.pi/L; k=np.hypot(u,h); I1=(wr*r*jv(1,u*r)**2).sum(); I0=(wr*r*jv(0,u*r)**2).sum(); V=L/2*(I0*u*u+I1*h*h); return k,V/(L/2*jv(0,u)**2*u*u+2*I1*h*h)
for L in (2.,1.5,3.): k,y=TE011(L); print('pipe TE011 L=%.1f: k %.5f G %.2f ohm share of ceiling A %.6f'%(L,k,Z0*k*y,2*y/max(1,L/2))); need(2*y/max(1,L/2)<1+1e-9,'ceiling A'); need(L!=2. or abs(y-.5)<1e-9,'TE011 reaches the ceiling')
for a in (.01,.03,.1,.3):  # one rod on the axis, TM010: ceiling C and the true value, L = 5 Rc
    f=lambda u:jv(0,u)*yv(0,u*a)-yv(0,u)*jv(0,u*a); xs=np.linspace(2.41,2.41+4/(1-a),400); i=np.flatnonzero(np.sign(f(xs[:-1]))*np.sign(f(xs[1:]))<0)[0]; u=brentq(f,xs[i],xs[i+1])
    D=lambda s:jv(1,u*s)*yv(0,u*a)-yv(1,u*s)*jv(0,u*a); x,wx=q(a,1); I=(wx*x*D(x)**2).sum(); y=5*I/(5*(D(1.)**2+a*D(a)**2)+2*I); print('pipe with one rod on the axis, radius %.2f Rc, L = 5 Rc: k Rc %.4f, share of ceiling C %.4f'%(a,u,y*(2+2/5))); need(y*(2+2/5)<1,'ceiling C')
end()
