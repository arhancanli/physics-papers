"""own strain check of the new function s: s(y)+D(W_l) >= 0. Loss from the minimum to the grid, one direction at a time: (range/2)(1-cos(degree x half step)) for a trigonometric polynomial. Half of the x-period (shift-reflection), half of the channel (inversion)."""
from base import *
SC=[.7054,.05,6.4988,-11.1464,5.2559];C={k:v for k,v in SOL.items() if core.inside(k,(14,17,32))};L,N,J=[max(k[i] for k in C) for i in (1,2,3)];deg=J+2;Mx,Mz,My=320,416,1080
ys=[(arb.pi()*k/My).cos() for k in range(My//2+1)];F=prof(J,ys);y=np.array([float(t.mid()) for t in ys]);q=.5*((1-math.cos(L*math.pi/Mx))+(1-math.cos(N*math.pi/Mz))+(1-math.cos(deg*math.pi/(2*My))));ex=np.exp(2j*np.pi*np.outer(np.arange(Mx//2),np.arange(-L,L+1))/Mx);ez=np.exp(2j*np.pi*np.outer(np.arange(Mz),np.arange(-N,N+1))/Mz);lo,hi=9.,-9.;where=None
a=(1j*al*np.arange(-L,L+1))[:,None];b=(1j*ga*np.arange(-N,N+1))[None,:]
for c0 in range(0,len(ys),40):
    V,D=core.fourier(C,F[:,:,c0:c0+40],False,y[c0:c0+40])
    for i in range(V.shape[3]):
        g=[[(ex@X@ez.T).real for X in (V[:,:,k,i]*a,D[:,:,k,i],V[:,:,k,i]*b)] for k in range(3)];s=sum(cc*y[c0+i]**(2*m) for m,cc in enumerate(SC));M=np.stack([np.stack([.5*(g[r][t]+g[t][r]) for t in range(3)],-1) for r in range(3)],-2)
        p=.5*(M[...,0,1]**2+M[...,0,2]**2+M[...,1,2]**2)*2+.5*(M[...,0,0]**2+M[...,1,1]**2+M[...,2,2]**2);r=2*np.sqrt(p/3)+1e-300;det=M[...,0,0]*(M[...,1,1]*M[...,2,2]-M[...,1,2]**2)-M[...,0,1]*(M[...,0,1]*M[...,2,2]-M[...,1,2]*M[...,0,2])+M[...,0,2]*(M[...,0,1]*M[...,1,2]-M[...,1,1]*M[...,0,2]);f=np.arccos(np.clip(4*det/r**3,-1,1))/3      # trace 0: roots r cos(f+2 pi k/3)
        assert abs(M[...,0,0]+M[...,1,1]+M[...,2,2]).max()<1e-10;e0=s+(r*np.cos(f+2*np.pi/3)).min();lo=min(lo,float(e0));hi=max(hi,float(s+(r*np.cos(f)).max()))
        if e0<=lo: where=y[c0+i]
    chk()
S_=(hi-lo+2e-6)/(1-2*q);note('RESULT check strain','OK' if lo-1e-6-q*S_>0 else 'FAIL','degrees',L,N,deg,'grid %dx%dx%d'%(Mx//2,Mz,My//2+1),'min %.5f (at y=%.3f) max %.4f loss <= %.5f so s+D >= %.5f'%(lo,where,hi,q*S_,lo-1e-6-q*S_))
