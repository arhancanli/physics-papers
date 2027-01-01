# Entrance region and temperature-dependent viscosity: marching solution of the boundary-layer equations between isothermal walls.
# Units: Uin = 1, gap half-width (or cell width) = 1, x in units Uin a^2/nu_hot, rho = 1. R = heat/(A DT sqrt(k rho c dp/mu_hot)).
import numpy as np, resource
from scipy.linalg import solve_banded
CS=0.6381726863
def march(Pr,b=0.0,q=None,n=140,gr=1.045,transverse=True,x0=1e-7):
    t=np.linspace(0,1,n+1); e=(np.exp(3*t)-1)/(np.exp(3)-1)          # graded, fine at the wall
    if q: r=1/(q-1)+e; f=r.copy()                                       # ring cell around a wire, R/r0 = q, width 1
    else: r=e; f=np.ones(n+1)
    c=(r[1:]+r[:-1])/2; vol=np.diff(r**2)/2 if q else np.diff(r)
    A=vol.sum(); u=np.ones(n); S=np.ones(n); F=np.zeros(n+1); x=0;dx=x0;dp=0;wall=0;out=[]
    dist=np.empty(n); dist[0]=c[0]-r[0]; dist[1:]=np.diff(c)
    def solve(un,F,visc,rhs,dx):
        g=f[:n]*visc/dist                                                # face conductances, face 0 = wall, outer face no flux
        ab=np.zeros((3,n)); gp=np.append(g[1:],0); Fp=F[1:].copy(); Fp[-1]=0; Fm=F[:-1].copy(); Fm[0]=0
        ab[1]=vol*un/dx+g+gp-Fp/2+Fm/2; ab[0,1:]=(-gp+Fp/2)[:-1]; ab[2,:-1]=(-g-Fm/2)[1:]
        return solve_banded((1,1),ab,rhs),g[0]
    while x<3*max(Pr,.3):
        un=u.copy(); Sn=S.copy()
        for it in range(4):
            m=np.exp(b*np.concatenate([[S[0]/2],(S[1:]+S[:-1])/2]))
            sol,_=solve(un,F,m,np.c_[vol*un*un/dx,vol],dx); g=(A-vol@sol[:,0])/(vol@sol[:,1]); u=sol[:,0]+g*sol[:,1]
            if transverse: F=np.concatenate([[0],-np.cumsum(vol*(u-un)/dx)]); F[-1]=0
            S,gw=solve(un,F,np.ones(n)/Pr,vol*un*Sn/dx,dx)
        x+=dx; dp+=g*dx; wall+=gw*S[0]*dx; H=vol@(u*(1-S)); out.append((x,dp,H/A,wall/A,u.max()))
        dx*=gr
    o=np.array(out); R=o[:,2]*np.sqrt(Pr/o[:,1]); Rt=o[:,2]*np.sqrt(Pr/(o[:,1]+.5)); i=R.argmax(); j=Rt.argmax()
    bal=abs(o[:,3]-o[:,2]).max()
    return R[i],Rt[j],o[i,0],o[i,2],bal
if __name__=="__main__":
    print("uniform inlet. R static: dp counted from the inlet plane; R total: plus rho Uin^2/2. ceiling %.4f"%CS)
    for name,q in (("slot",None),("wire cell R/r0=3",3),("wire cell R/r0=10",10)):
        for Pr in ((.01,.1,.7,1,2,4,7,20,100,3000) if q is None else (.7,7,100,3000)):
            r=march(Pr,q=q); print("%-18s Pr %-6g R static %.4f  total %.4f  (x* %.3g, outlet warmth %.2f) balance %.1e"%((name,Pr)+r))
    r=march(7.,n=280,gr=1.022); print("finer grid slot Pr 7: %.4f %.4f"%r[:2])
    for b in (np.log(3.2),np.log(10),-np.log(3.2)):
        for Pr in (2,3000):
            r=march(Pr,b=b); print("viscosity cold/hot %.2f Pr_hot %g: R (with mu_hot) static %.4f total %.4f; with mu_cold %.4f"%(np.exp(b),Pr,r[0],r[1],r[0]*np.exp(b/2)))
    r=march(7.,transverse=False); print("CONTROL transverse velocity dropped: heat balance error %.1e (must be large)"%r[4], "ok" if r[4]>1e-3 else "CONTROL FAILED")
    print("peak MB",resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)
