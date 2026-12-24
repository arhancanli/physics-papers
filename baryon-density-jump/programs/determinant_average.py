# Average of det(M + D_mu[U]) over independent Haar SU(3) matrices on the 4x4 torus (antiperiodic in both directions), at mu = 0 and at real mu,
# against the exact loop sums of loops_4x4.cpp (formula (2.1)). Checks the monomer-dimer-baryon form with all its signs. 30000 samples for each M.
import numpy as np, sys
rng=np.random.default_rng(20261224); T=L=4; V=16
def haar(n):
    z=(rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)))/np.sqrt(2); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    det=np.linalg.det(q); q[:,:,0]/=det[:,None]; return q
def run(M,mus,B,nb):
    acc={m:[] for m in mus}
    for _ in range(nb):
        U=haar(2*V*B).reshape(B,2,V,3,3)
        for m in mus:
            D=np.zeros((B,V,3,V,3),complex)
            for t in range(4):
                for x in range(4):
                    s=4*t+x; y=4*((t+1)%4)+x; e=-1. if t==3 else 1.
                    D[:,s,:,y,:]+=e*np.exp(m)*U[:,0,s]; D[:,y,:,s,:]-=e*np.exp(-m)*np.conj(U[:,0,s]).transpose(0,2,1)
                    y=4*t+(x+1)%4; e=(-1.)**t*(-1. if x==3 else 1.)
                    D[:,s,:,y,:]+=e*U[:,1,s]; D[:,y,:,s,:]-=e*np.conj(U[:,1,s]).transpose(0,2,1)
            A=D.reshape(B,48,48)+M*np.eye(48); acc[m].append(np.linalg.det(A).real.mean())
    for m in mus:
        a=np.array(acc[m]); e=a.std(ddof=1)/np.sqrt(len(a)); x=EX[M][mus.index(m)]; dev.append(abs(a.mean()-x)/e); print('M=%g mu=%.6f: average %.5e +- %.1e, exact %.5e, difference %.1f standard errors'%(M,m,a.mean(),e,x,(a.mean()-x)/e),flush=True)
EX={1.:(6.3769987007e13,6.449278825e13,2.450781841e14),2.:(5.0958076156e20,5.111199770e20,2.836224754e21)}; dev=[]; np.seterr(all='ignore')   # some builds of numpy print false warnings in matrix products
P0={1.:1.98664399,2.:2.98000750}
for M,B,nb in ((1.,100,300),(2.,100,300)): run(M,[0.,0.5*P0[M]/3,P0[M]/3],B,nb)
print('RESULT determinant average '+('PASS' if max(dev)<4 else 'FAIL')); sys.exit(int(max(dev)>=4))
