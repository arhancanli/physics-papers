"""Free-electron inputs of the lower bound for all temperatures (Section 10).
(1) end potential u with a gap c/n for the whole box and for the rest chain; (2) kernel bounds; (3) exchange of the rest chain;
(4) lowest order of <S.Q>/(J log(e n)); (5) x coth x <= 1 + x tanh x."""
import numpy as np, resource, sys
np.seterr(all='ignore')
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>95: print("STOP memory",m); sys.exit(3)
    return m
def box(n,t0,EF,u):
    d=np.full(n,-EF); d[-1]+=u; o=-np.ones(n-1); o[0]=-t0; return np.diag(d)+np.diag(o,1)+np.diag(o,-1)
kap=lambda x: np.where(x<=1,1.0,np.where(x>=2,0.0,0.5*(1+np.cos(np.pi*(np.clip(x,1,2)-1)))))
x=np.linspace(1e-3,30,4000); print("(5) max of x coth x -1 - x tanh x:",f"{np.max(x/np.tanh(x)-1-x*np.tanh(x)):.2e}")
for t0,EF in ((1.0,0.0),(np.sqrt(2),0.0),(1.0,1.3),(np.sqrt(2),-1.0)):
    for R,n in ((3,45),(6,90),(12,180)):
        m=2*R+1; best=None
        for u in np.linspace(-1,1,21):
            g=min(np.abs(np.linalg.eigvalsh(box(n,t0,EF,u))).min(),np.abs(np.linalg.eigvalsh(box(n-m,1.0,EF,u))).min())
            if best is None or g>best[0]: best=(g,u)
        gap,u=best; e,v=np.linalg.eigh(box(n,t0,EF,u)); k=kap(np.arange(n)/R); s1=s2=0
        ts=np.concatenate([[0.0],np.geomspace(.1,20*n,60)])
        for t in ts:   # T=0 kernel, t>0 and t<0
            for sg in (1,-1):
                w=np.exp(-t*np.abs(e))*((e*sg)>0); f=np.exp(0.3*gap*t)*(1+t); G=(v[:m]*w)@v[:m].T
                s1=max(s1,f*np.abs(G).max()); s2=max(s2,f*(k[:m,None]*G**2).sum(0).max())
        er,vr=np.linalg.eigh(box(n-m,1.0,EF,u)); wr=vr[0]**2; T=1/(50*n); om=np.pi*T*(2*np.arange(int(3/T))+1); err=0
        z=EF+1j*om; r=np.sqrt(z*z-4); z1=(z-r)/2; z2=(z+r)/2; zet=np.where(np.abs(z1)<1,z1,z2)
        xs=(np.arange(60)+.5)/60
        for a in range(0,len(om),1000):
            o=om[a:a+1000]; Dn=(wr[None,:]/(1j*o[:,None]-er[None,:])).sum(1); Z=zet[a:a+1000]
            # integral over x of 1/|Im D^x| in closed form (Im linear in x)
            A,B=np.abs(Z.imag),np.abs(Dn.imag); I=np.where(np.abs(A-B)<1e-12*A,1/A,np.log(A/B)/(A-B)); err+=2*2*T*np.sum(np.abs(Dn-Z)*np.minimum(I,1/o))
        # first order of <V>: -(3/8)*2... = -J (3/8) sum_j k_j int |G_j0(t) G_0j(-t)| dt ; at T=0 int over t in R
        Pp=v[:,e>0];Pm=v[:,e<0];ep,em=e[e>0],-e[e<0]; cl=(3/8)*2*np.einsum('a,b,ab->',Pp[0],Pm[0],((Pp.T*k)@Pm)/(ep[:,None]+em[None,:]))
        assert gap*n>1 and s1<1.5 and s2<1.5 and err*n<4
        print(f"t0={t0:.2f} E_F={EF:+.1f} R={R:2d} n={n}: u={u:+.1f} gap*n={gap*n:.2f} | sup (1+t)e^(.3 gap t)|G|={s1:.3f}, column sum {s2:.3f} | exchange error*n={err*n:.2f} | lowest order of -<S.Q>/(J log en)={cl/np.log(np.e*n):.4f}",flush=True); guard()
guard(); print("RESULT OK, memory below 95 MB")
