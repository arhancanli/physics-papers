"""Area sums, program 2: momentum space in all four directions. Moments 1,x,xx,a,ax,aa (a=int x dy) are carried along the walk at each momentum
of the grid (Z/N)^4; only the endpoint is projected on 0 by the average over momenta. Winding walks add positive terms.
S = squared Hilbert-Schmidt norm of (DT)^m, m=L/2 (D phases, T corner matrix), so C_l <= S (1+6 tau)^(l-L) for l>=L"""
import numpy as np
def areas(tau,L=100,N=28,moments=True):
    h=N//2; tri=[(i,j) for i in range(h+1) for j in range(i,h+1)]; A=np.zeros(L+1); C=np.zeros(L+1); tot=0.; S=0.
    full=lambda i:1. if i in(0,h) else 2.
    M=np.full((8,8),tau); 
    for d in range(8): M[d,d]=1.; M[d,d^1]=0.
    for i1 in range(h+1):
        K=np.array([(i1,i2,i3,i4) for i2 in range(h+1) for i3,i4 in tri]); w=np.array([full(a)*full(b)*full(c)*full(d)*(1 if c==d else 2) for a,b,c,d in K])/N**4; tot+=w.sum()
        z=np.exp(2j*np.pi*K/N); ph=np.stack([z[:,0],z[:,0].conj(),z[:,1],z[:,1].conj(),z[:,2],z[:,2].conj(),z[:,3],z[:,3].conj()],1)
        for f in (0,2,4,6):                                 # first step +e1,+e2,+e3,+e4 ; factor 2 for the opposite one
            V=np.zeros((6 if moments else 1,len(K),8),complex); V[0,:,f]=ph[:,f]
            if f==0 and moments: V[1,:,0]=ph[:,0]; V[2,:,0]=ph[:,0]
            for l in range(2,L+1):
                U=V@M
                if not moments: V=(U[0]*ph)[None]; C[l]+=2*(w*(V@M)[0][:,f].real).sum()
                if l==L//2: S=max(S,8*(w*(abs((U[0]*ph)@M)**2).sum(1)).sum()) if f==0 else S
                if not moments: continue
                u0,x,xx,a,ax,aa=[U[i]*ph for i in range(6)]
                for d,s in ((0,1.),(1,-1.)):               # step s along x: x->x+s
                    xx[:,d]+=2*s*x[:,d]+u0[:,d]; x[:,d]+=s*u0[:,d]; ax[:,d]+=s*a[:,d]
                for d,s in ((2,1.),(3,-1.)):               # step s along y: a->a+s x
                    aa[:,d]+=2*s*ax[:,d]+xx[:,d]; ax[:,d]+=s*xx[:,d]; a[:,d]+=s*x[:,d]
                V=np.stack([u0,x,xx,a,ax,aa]); q=(V@M)[:,:,f]
                C[l]+=2*(w*q[0].real).sum(); A[l]+=2*(w*q[5].real).sum()
    assert abs(tot-1)<1e-12; return A,C,S
