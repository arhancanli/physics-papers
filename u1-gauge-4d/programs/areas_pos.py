"""Area sums, program 1: position space (x1,x2) for the area, Fourier space for the directions 3,4.
S = sum over endpoints and last steps of the squared weights of the L/2-step walks with first step +e1 (m=L/2). With D(k) the phases, T the 8x8 corner matrix, F=D(TD)^(m-1): C_l = mean over k of tr (DT)^l,
and |tr(F T (DT)^(l-2m) F T)| <= |F|_HS^2 |T|^2 |DT|^(l-2m), |T|=1+6 tau; so C_l <= 8 S (1+6 tau)^(l-L+2) for l>=L.
A_l = sum over closed non-reversing walks of l steps from 0 in Z^4 of tau^corners*(area in the 12-plane)^2, C_l the same without area.
Walks that wind around Z/N in directions 3,4 are counted too (positive terms), so for l>=N the numbers are upper bounds."""
import numpy as np
def areas(tau,L=100,N=28,area=True):
    X=L//2; n=2*X+3; c=X+1; pos=np.arange(n)-c; h=N//2
    ks=[(i,j) for i in range(h+1) for j in range(i,h+1)]
    wt=np.array([(1 if i in(0,h) else 2)*(1 if j in(0,h) else 2)*(1 if i==j else 2) for i,j in ks],float)/N**2; assert abs(wt.sum()-1)<1e-12
    A=np.zeros(L+1); C=np.zeros(L+1); S=0.; x1=pos[:,None].astype(float)
    for b in np.array_split(np.arange(len(ks)),max(1,len(ks)//12)):
        k3=2*np.pi*np.array([ks[i][0] for i in b])/N; k4=2*np.pi*np.array([ks[i][1] for i in b])/N; w=wt[b]
        ph=[None]*4+[np.exp(1j*k3),np.exp(-1j*k3),np.exp(1j*k4),np.exp(-1j*k4)]
        for first,mult in (((0,4.),(4,4.)) if area else ((0,8.),)):               # first step +e1 (same as +-e1,+-e2) or +e3 (same as +-e3,+-e4); k3,k4 symmetrised
            F=np.zeros((3 if area else 1,8,len(b),n,n),complex)          # moments a^0,a^1,a^2 of a=int x1 dx2 ; last step d ; k ; x1 ; x2
            if first==0: F[0,0,:,c+1,c]=1.
            else: F[0,4,:,c,c]=ph[4]
            lim=1
            for l in range(2,L+1):
                T=F.sum(1); G=np.empty_like(F)
                for d in range(8):
                    s=tau*(T-F[:,d^1])+(1-tau)*F[:,d]
                    if d==0: G[:,0]=0; G[:,0,:,1:]=s[:,:,:-1]
                    elif d==1: G[:,1]=0; G[:,1,:,:-1]=s[:,:,1:]
                    elif d<4:
                        z=x1 if d==2 else -x1
                        if area: s=np.stack([s[0],s[1]+z*s[0],s[2]+2*z*s[1]+z*z*s[0]])
                        G[:,d]=0
                        if d==2: G[:,d,...,1:]=s[...,:-1]
                        else: G[:,d,...,:-1]=s[...,1:]
                    else: G[:,d]=s*ph[d][None,:,None,None]
                G[...,0,:]=0; G[...,-1,:]=0; G[...,:,0]=0; G[...,:,-1]=0; F=G
                o=F[:,:,:,c,c]; v=tau*(o.sum(1)-o[:,first]-o[:,first^1])+o[:,first]
                C[l]+=mult*(w*v[0].real).sum(); A[l]+=mult*(w*v[-1].real).sum()
                if l==L//2 and first==0: S+=(w[:,None,None]*(abs(F[0])**2).sum(0)).sum()
    return A,C,S
