# CONTROL for Lemma 5.1: with a Fourier derivative the kinetic matrix is not local, and the bound fails on a grid. The failing cases are repeated on finer grids:
# the spurious amplitude at the top of the barrier falls like the fourth power of the step. With a three-point derivative the bound holds on every grid.
import numpy as np, scipy.linalg as la
low=lambda A: la.eigh(A,eigvals_only=True,subset_by_index=[0,0])[0]
a1=.6; fails=None; res={}
for name in ('spectral','three-point'):
    prev=None
    for q in (400,800):
        h=2*np.pi/q; x=h*np.arange(q); rng=np.random.default_rng(1); out=[]
        if name=='spectral':
            k=np.fft.fftfreq(q,1/q); c=np.fft.ifft(k**2).real; K=la.toeplitz(c)
        else: K=(2*np.eye(q)-np.roll(np.eye(q),1,0)-np.roll(np.eye(q),-1,0))/h**2
        for trial in range(31):
            U=10**rng.uniform(-3,-.5); m=np.minimum(abs(x-1.6),abs(x-4.7)); B=m<a1; am=rng.uniform(1,3)
            v=.4*sum(rng.normal()*np.cos(i*x+rng.uniform(0,6)) for i in range(1,4)); v=np.where(B,am,v)
            if fails is not None and trial not in fails: continue
            H=U/2*K+np.diag(v); E=low(H); lo,hi=0,5
            for _ in range(12):
                G=(lo+hi)/2
                if low(H-G*np.diag((m<=a1)*1.))-E>=-G/16: lo=G
                else: hi=G
            G=lo
            if G<1e-6: continue
            ev,W=la.eigh(H,subset_by_value=[E-1,E+G/2]); kap=np.sqrt(G/2/U); F=kap*np.maximum(a1-m,0)
            out.append((trial,np.linalg.norm(np.exp(F)[:,None]*W,2),np.linalg.norm(W[m<.05],2),F.max(),kap*h))
        o=np.array(out)
        if fails is None: fails=set(o[o[:,1]>2,0].astype(int)); o=o[o[:,1]>2]; print('failing cases at q=400:',sorted(int(z) for z in fails),flush=True)
        o=np.array([z for z in o if int(z[0]) in fails])
        rat='' if prev is None else ' ratio of floors to the grid before: '+' '.join('%.1f'%z for z in prev/o[:,2])
        prev=o[:,2]; res[name,q]=(int((o[:,1]>2).sum()),o[:,1].max(),0 if not rat else min(float(z) for z in rat.split(':')[1].split()))
        print(name,'q=%d'%q,'failures %d of %d'%((o[:,1]>2).sum(),len(o)),'max|e^F P|=%.3g'%o[:,1].max(),'min..max F %.1f..%.1f'%(o[:,3].min(),o[:,3].max()),'amplitude at the top %.1e..%.1e'%(o[:,2].min(),o[:,2].max()),rat,flush=True)
good=res['spectral',400][0]>0 and res['spectral',800][2]>12 and max(res['three-point',q][1] for q in (400,800))<=2
print('RESULT','PASS' if good else 'CHECK')
