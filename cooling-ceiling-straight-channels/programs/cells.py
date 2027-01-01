# Resolved plane cells, sizes, equal-wall-area comparison, Reynolds numbers, equal pumping power, fins on a base, one published cooler.
import numpy as np, resource
from scipy.optimize import minimize_scalar, minimize
CS=0.6381726863; LAM=5/3
NU=-minimize_scalar(lambda a:-(1-np.exp(-a))*(LAM+a)/a,bounds=(.1,3),method='bounded',options=dict(xatol=1e-12)).fun; CF=.5*NU/(np.sqrt(2)*LAM**.75)
def modes(ar,K,U=None):
    G=np.linalg.inv(K); G=(G+G.T)/2; U=G@ar if U is None else U; D=np.sqrt(ar*U); mu,V=np.linalg.eigh(G*np.outer(D,D)); return (V.T@D)**2,1/np.maximum(mu,1e-14*mu.max()),ar.sum(),U
def at(m,b): w,lam,A,U=m; return (w*-np.expm1(-lam/b**4)).sum()/A*b*b       # every length multiplied by b (units l0)
def opt(m):
    g=np.linspace(np.log(.02),np.log(60),90); f=lambda s:-at(m,np.exp(s)); j=np.argmin([f(s) for s in g]); r=minimize_scalar(f,bounds=(g[max(j-1,0)],g[min(j+1,89)]),method='bounded'); return -r.fun,np.exp(r.x)
def radial(e,d):
    c=(e[1:]+e[:-1])/2; n=len(c); vol=abs(e[1:]**(d+1)-e[:-1]**(d+1))/(d+1); lg=(lambda a,b:1/abs(np.log(b/a))) if d else (lambda a,b:1/abs(b-a))
    K=np.zeros((n,n)); K[0,0]=lg(e[0],c[0])
    for i in range(n-1): g=lg(c[i],c[i+1]); K[i,i]+=g;K[i+1,i+1]+=g;K[i,i+1]-=g;K[i+1,i]-=g
    return vol,K
def mask(F,walls):                                                          # F True = fluid; sides in walls are wall, other sides mirror planes
    N,M=F.shape; idx=-np.ones(F.shape,int); idx[F]=np.arange(F.sum()); K=np.zeros((F.sum(),)*2)
    for i in range(N):
        for j in range(M):
            p=idx[i,j]
            if p<0: continue
            for u,v,s in ((1,0,'E'),(-1,0,'W'),(0,1,'N'),(0,-1,'S')):
                a,b=i+u,j+v
                if 0<=a<N and 0<=b<M:
                    if F[a,b]: K[p,p]+=1;K[p,idx[a,b]]-=1
                    else: K[p,p]+=2
                elif s in walls: K[p,p]+=2
    return np.ones(F.sum()),K
slot=modes(*radial(np.linspace(0,1,201),0)); Rs,as_=opt(slot); print("slot R %.4f half gap %.3f l0, l0=(alpha mu L^2/dp)^(1/4)"%(Rs,as_))
print("plane cells on a grid (error about .005):")
for nm,N,M,wl in (("square duct",16,16,"EN"),("square, finer",32,32,"EN"),("rectangle 1:2",32,16,"EN"),("rectangle 1:5",50,10,"EN")): print("  %-15s R %.4f"%(nm,opt(modes(*mask(np.ones((N,M),bool),wl)))[0]))
T=np.array([[j+.5<(i+.5)*np.tan(np.pi/3)*1.0 and j+.5<(52-i-.5)*np.tan(np.pi/3) for j in range(23)] for i in range(26)]); print("  half equil. triangle (staircase) R %.3f"%opt(modes(*mask(T,"S")))[0])
for sh in (.25,.11,.04,.01):
    N=30; r=N*np.sqrt(4*sh/np.pi); i,j=np.meshgrid(np.arange(N)+.5,np.arange(N)+.5,indexing='ij'); F=i*i+j*j>r*r; q=1/np.sqrt(1-F.mean())
    R=opt(modes(*mask(F,"")))[0]; ring=opt(modes(*radial(np.exp(np.linspace(0,np.log(q),201)),1)))[0]; print("  square array of round wires, solid %.3f: R %.4f (ring cell %.4f)  gain over slot %.1f per cent"%(1-F.mean(),R,ring,100*(R/Rs-1)))
print("ring cells: size at the optimum, wall area, Reynolds number")
ex=(("water 20 C, 1 kPa, 0.3 m",1.43e-7,1.0e-3,998.,1e3,.3),("water 20 C, 10 kPa, 1 m",1.43e-7,1.0e-3,998.,1e4,1.),("air 20 C, 20 Pa, 0.1 m",2.1e-5,1.8e-5,1.2,20.,.1),("solute D=1e-9, water, 1 kPa, 0.25 m",1e-9,1.0e-3,998.,1e3,.25))
for q in (0,2,3,5,10):
    m=slot if q==0 else modes(*radial(np.exp(np.linspace(0,np.log(q),201)),1)); R,b=opt(m); ap=1. if q==0 else (q*q-1)/2; uq=(m[0].sum()/m[2])*b*b
    if q==0: hw0=R*b*ap
    same_s=at(slot,b*ap); mm=at(m,as_/ap)
    print("  %s R %.4f  r0 %.3f l0  cell R %.3f l0  heat per wall area/slot %.2f | slot with this wall area %.3f | this cell with the slot's wall area %.3f"%("slot     " if q==0 else "R/r0=%-4g"%q,R,b if q else 0,b*(q or 1),R*b*ap/hw0,same_s,mm))
    for nm,al,mu,rho,dp,L in ex:
        l0=(al*mu*L*L/dp)**.25; U=uq*np.sqrt(al*dp/mu); print("      %-36s U %.3g m/s  %s %.3g mm  Re(4A/P) %.0f"%(nm,U,"gap" if q==0 else "wire diam.",2e3*b*l0,rho*U*4*ap*b*l0/mu)) if q in (0,5) else None
print("fins on a base: constant .4204 (any), lambda 5/3: nu %.5f constant %.5f"%(NU,CF))
Ks=148/.598
def fin(p,kk=Ks,ny=70,nz=9,plug=False):
    a,b=np.exp(p); l=np.sqrt(kk/.6); s=np.linspace(0,1,ny+1)**2*4*l; y=(s[1:]+s[:-1])/2; h=np.diff(s); dz=a/nz
    n=ny*(nz+1); K=np.zeros((n,n)); base=np.zeros(n); I=lambda i,k:i*(nz+1)+k     # k=nz is the fin
    def link(p,q,g): K[p,p]+=g;K[q,q]+=g;K[p,q]-=g;K[q,p]-=g
    for i in range(ny):
        for k in range(nz+1):
            w=b*kk if k==nz else dz
            if i==0: K[I(0,k),I(0,k)]+=w/(y[0])
            else: link(I(i,k),I(i-1,k),w/(y[i]-y[i-1]))
        link(I(i,nz),I(i,0),h[i]*2/dz)
        for k in range(nz-1): link(I(i,k),I(i,k+1),h[i]/dz)
    c=np.array([I(i,k) for i in range(ny) for k in range(nz)]); so=np.array([I(i,nz) for i in range(ny)])
    Kc=K[np.ix_(c,c)]-K[np.ix_(c,so)]@np.linalg.solve(K[np.ix_(so,so)],K[np.ix_(so,c)])
    ar=(h[:,None]*np.full(nz,dz)).ravel(); u=np.linalg.solve(K[np.ix_(c,c)],ar)     # velocity zero on fin and floor
    if plug: u=np.full_like(u,u.max()*3)
    m=modes(ar,Kc,u); return at(m,1.)*m[2]/(a+b)/np.sqrt(kk)
r=minimize(lambda p:-fin(p),[np.log(1.5),np.log(1.5)],method='Nelder-Mead',options=dict(maxiter=45,xatol=.01,fatol=1e-5)); a,b=np.exp(r.x)
print("  best slots: h %.4f = %.3f of .4204, %.3f of %.4f; half gap %.2f l0, metal share %.2f"%(-r.fun,-r.fun/.4204,-r.fun/CF,CF,a,b/(a+b)))
print('  finer grid: %.4f'%fin(r.x,Ks,90,11))
c=fin([.4,.4],plug=True); print("  CONTROL flow three times the slot maximum everywhere: %.3f %s"%(c,"exceeds as it must" if c>.4204 else "CONTROL FAILED"))
print("equal pumping power (pressure drop times volume flow): best of R/(mean speed/U0)^(1/3), against slots")
def optp(m): g=np.linspace(np.log(.02),np.log(60),90); f=lambda s:-at(m,np.exp(s))/(m[0].sum()/m[2]*np.exp(2*s))**(1/3); j=np.argmin([f(s) for s in g]); return -minimize_scalar(f,bounds=(g[max(j-1,0)],g[min(j+1,89)]),method='bounded').fun
p0=optp(slot); print("  pipe %.3f"%(optp(modes(*radial(1-np.linspace(0,1,201)*(1-1e-9),1)))/p0),"".join("  ring cell R/r0=%d %.3f"%(q,optp(modes(*radial(np.exp(np.linspace(0,np.log(q),201)),1)))/p0) for q in (2,3,5,10)),"  plug flow %.3f"%(-minimize_scalar(lambda x:-(1-np.exp(-x))/x**(1/3),bounds=(.1,9),method='bounded').fun/p0))
print("low fins, height x*sqrt(ks L/(rho c U0)): ceiling / slots with the best metal share (1-D fin estimate); metal conducting along the stream / not")
def cb(l,x): n=2. if l==2 else -minimize_scalar(lambda a:-(1-np.exp(-a))*(l+a)/a,bounds=(1e-3,5),method='bounded').fun; k=np.sqrt(2/np.sqrt(l)); return n/(2*l*k)*(1-np.exp(-2*x/k))
ph=np.linspace(.002,.9,900)
for x in (.05,.25,.5,1,2,3,5): s=(np.sqrt(ph*(1-ph)*Rs)*np.tanh(x*np.sqrt((1-ph)*Rs/ph))).max(); print("  x=%-4g %.3f / %.3f"%(x,cb(2,x)/s,min(cb(l,x) for l in np.linspace(.6,1.99,57))/s))
print("one published straight-channel water cooler, K cm2/W: measured / ceiling(mu 20 C) / ceiling(mu at 90 C)")
for nm,ks,dp,L,B,R in (("silicon 50/50 um, depth 302, 1 cm, 214 kPa",148,2.137e5,.01,302e-6,71/790),):
    o=[]
    for mu in (1.002e-3,.315e-3):
        g=np.sqrt(.598*4.174e6*dp/mu)/np.sqrt(2)/L; l=np.sqrt(ks/g); o.append(1e4/(.5*np.sqrt(ks*g)*(1-np.exp(-2*B/l))))
    print("  %-44s %.3f / %.3f / %.3f"%(nm,R,*o))
print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
