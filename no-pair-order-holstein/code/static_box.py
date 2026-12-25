# Inequality (S) of Section 11, second program: ordinary double precision (NOT rigorous about rounding; margin 1e-9 kept), numpy.
# Boxes in the variables (alpha, G, mu). Units kappa = 1, T = 4 tau^2 = 2/d. Levels: 34 equidistant values from g to 1.7U, both signs, and U.
import math, resource, numpy as np
def run(U,T,g,marg,cap=3_000_000):
    R=np.unique(np.r_[g,np.linspace(g,1.7*U,34)]); grid=lambda lo,hi,n:(np.linspace(lo,hi,n+1)[:-1],np.linspace(lo,hi,n+1)[1:])
    a1,a2=grid(0,g,20); G1,G2=grid(0,math.sqrt(g*g+T),30); m1,m2=grid(-1.,1.,40)
    i,j,k=[x.ravel() for x in np.meshgrid(np.arange(20),np.arange(30),np.arange(40),indexing='ij')]
    B=np.stack([a1[i],a2[i],G1[j],G2[j],m1[k],m2[k]],1); tot=0; worst=-9
    for it in range(40):
        B=B[(B[:,3]>=B[:,0]-1e-12)&(B[:,2]<=np.sqrt(B[:,1]**2+T)+1e-12)]          # alpha <= G <= sqrt(alpha^2+T)
        if len(B)==0: return True,tot,worst
        out=np.empty(len(B))
        for s in range(0,len(B),20000):
            al,ah,Gl,Gh,ml,mh=B[s:s+20000].T[:,:,None]; Gl=np.maximum(Gl,al)
            e=np.clip(.5*(T/np.maximum(Gl+al,1e-300)-(Gl-ah)),0,1e6)               # largest e_+ in the box
            up=np.maximum(np.sqrt((R-e)**2+T)-e,R); q=Gl-ah
            with np.errstate(divide='ignore',over='ignore',invalid='ignore'): e=np.where(q>1e-9,np.maximum(.5*(T/np.maximum(q,1e-9)-(Gl+al)),0),1e6)
            dn=np.maximum(np.sqrt((R-e)**2+T)-e,R)
            f=R+ah+2*mh; gu=np.where(f>=0,(R-al)*f,(R-ah)*f)/(2*U); f=R-al-2*ml; gd=np.where(f>=0,(R+ah)*f,(R+al)*f)/(2*U)
            out[s:s+20000]=np.minimum((gu-up).min(1),(gd-dn).min(1))+Gh[:,0]
        ok=out<=-marg-1e-9; tot+=int(ok.sum()); worst=max(worst,out[ok].max()) if ok.any() else worst
        C=B[~ok]
        if len(C)==0: return True,tot,worst
        ax=np.stack([C[:,1]-C[:,0],C[:,3]-C[:,2],C[:,5]-C[:,4]],1).argmax(1); lo,hi=C.copy(),C.copy(); r=np.arange(len(C)); mid=.5*(C[r,2*ax]+C[r,2*ax+1])
        lo[r,2*ax+1]=mid; hi[r,2*ax]=mid; B=np.r_[lo,hi]
        if len(B)>cap or resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>3e9: return False,tot,worst
    return False,tot,worst
allok=True
for d,U,g,marg in ((2,1.75,1.002,.002),(3,1.5,1.001,.0004)):
    T=2/d; a=np.linspace(-g,g,20001); X=((U*U-a*a-2*(U+a))/(2*U)+np.sqrt(a*a+T)-U).max()+3e-4    # mu >= 1: decreasing in mu
    ok,n,w=run(U,T,g,marg); ok=ok and X<-.12; allok&=ok
    print("d=%d U=%g kappa g=%g delta=%g: %s | boxes %d, largest accepted value %.7f | mu >= 1: at most %.4f"%(d,U,g,marg,"passed" if ok else "NOT PASSED",n,w,X),flush=True)
print("RESULT static_box_py:","PASSED (double precision, not rigorous)" if allok else "FAILED")
