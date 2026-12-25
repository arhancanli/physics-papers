# a2: atom of a1 (5 levels) and a quantised field, length gauge with completed square, modes k = 2*2^-n, lowest mode = infrared cutoff tau, at most two photons.
# Tested: gap(H_tau)/tau >= 3/4 (gap lemma); norm of (T_tau-z)^{-1}(1-P)D Phi_tau for |z| <= tau/4 bounded as tau -> 0 (response bound);
# dressed polarisability at w = tau/4 divided by the free one.
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, itertools
z=np.load(os.path.join(OUT,'atom.npz')); nl=5; T=z['T'][:nl]; D=z['D'][:nl,:nl]; print('levels',np.round(T,3))
M0=lambda w: sum(2*T[m]*D[0,m]**2/(T[m]**2-w**2) for m in range(1,nl)); q0=np.sqrt(sum((D[0,m]/T[m])**2 for m in range(1,nl)))
for g in (0.1,0.3,0.6):
    print('g=%.1f free atom: q=%.4f'%(g,q0))
    for nm in (2,4,6,8,10,12):
        ks=2.0*2.0**(-np.arange(nm)); G=np.sqrt(2/(3*np.pi)*ks*ks*np.log(2))*np.exp(-ks**2/8)
        occ=[o for n in range(3) for o in itertools.combinations_with_replacement(range(nm),n)]; ix={o:i for i,o in enumerate(occ)}; nf=len(occ); C=np.zeros((nf,nf))
        for o in occ:
            if len(o)<2:
                for m in range(nm): p=tuple(sorted(o+(m,))); C[ix[p],ix[o]]+=ks[m]*G[m]*np.sqrt(p.count(m))
        F=1j*(C-C.T); Hf=np.array([sum(ks[i] for i in o) for o in occ]); I=np.eye(nf)
        # centre D at its dressed mean value (two rounds), so that the truncation does not see a static dipole
        d=D[0,0]
        for _ in range(3):
            B=D-d*np.eye(nl); H=np.kron(np.diag(T),I)+np.kron(np.eye(nl),np.diag(Hf))+g*np.kron(B,F)+g*g*np.sum(ks*G**2)*np.kron(B@B,I)
            e,u=np.linalg.eigh(H); p=u[:,0]; BB=(B@p.reshape(nl,nf)).ravel(); d+=np.vdot(p,BB).real
        a=u.conj().T@BB; t=e-e[0]; s=ks[-1]; a2=np.abs(a[1:])**2; t=t[1:]
        q=[np.sqrt(np.sum(a2/(t-x)**2)) for x in (0,s/4,-s/4)]; w=s/4; Md=np.sum(2*t*a2/(t*t-w*w))
        print('  tau=%.5f gap/tau %.4f  q %.4f %.4f %.4f  M_dressed/M_free %.5f'%(s,t[0]/s,*q,Md/M0(w)),flush=True)
print('MB',rss())
