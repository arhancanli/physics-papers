# beta > 0 on the 4x4 torus (one space, one time direction), Haar links reweighted with exp((beta/3) sum Re tr U_p): canonical sums Z_Q (quark number Q) by a
# Fourier transform in imaginary mu around mu_c. Tests of Section 8: Z_Q = 0 unless 3 divides Q; Z_Q > 0 for 3 | Q; Z_12 = Z_YM (full lattice = pure gauge theory);
# pointwise bounds 0 <= ln det_E - |E| ln M <= |E| 4/(2M^2) for random sets E of coloured sites.
import numpy as np, sys
rng=np.random.default_rng(5); V=16
def haar(n):
    z=(rng.normal(size=(n,3,3))+1j*rng.normal(size=(n,3,3)))/np.sqrt(2); q,r=np.linalg.qr(z); d=np.einsum('nii->ni',r); q=q*(d/abs(d))[:,None,:]
    det=np.linalg.det(q); q[:,:,0]/=det[:,None]; return q
def dirac(U,B):
    F=np.zeros((B,V,3,V,3),complex);G=np.zeros_like(F);S=np.zeros_like(F)   # forward, backward time hops, space hops
    for t in range(4):
        for x in range(4):
            s=4*t+x; y=4*((t+1)%4)+x; e=-1. if t==3 else 1.
            F[:,s,:,y,:]+=e*U[:,0,s]; G[:,y,:,s,:]-=e*np.conj(U[:,0,s]).transpose(0,2,1)
            y=4*t+(x+1)%4; e=(-1.)**t*(-1. if x==3 else 1.)
            S[:,s,:,y,:]+=e*U[:,1,s]; S[:,y,:,s,:]-=e*np.conj(U[:,1,s]).transpose(0,2,1)
    return [a.reshape(B,48,48) for a in (F,G,S)]
def plaq(U,B):
    a=np.zeros(B)
    for t in range(4):
        for x in range(4):
            s=4*t+x;su=4*((t+1)%4)+x;sr=4*t+(x+1)%4
            a+=np.einsum('nab,nbc,ndc,nad->n',U[:,0,s],U[:,1,su],np.conj(U[:,0,sr]),np.conj(U[:,1,s])).real
    return a
P0={1.:1.98664399,2.:2.98000750}; nphi=30
np.seterr(all='ignore')
bad=0
for M in (1.,2.):
    B=100;nb=60;betas=(0.,0.5,1.); acc={b:[] for b in betas}; ym={b:[] for b in betas}; worst=[9.,-9.]
    m0=P0[M]/3
    for _ in range(nb):
        U=haar(2*V*B).reshape(B,2,V,3,3); F,G,S=dirac(U,B); act=plaq(U,B)
        c=np.zeros((B,nphi),complex)
        for k in range(nphi):
            w=np.exp(m0+2j*np.pi*k/nphi/4); c[:,k]=np.linalg.det(M*np.eye(48)+S+F*w+G/w)
        z=np.fft.fft(c,axis=1).real/nphi    # coefficient of e^{i phi Q}: e^{4 m0 Q} Z_Q
        for b in betas:
            r=np.exp(b/3*act); acc[b].append((z*r[:,None]).mean(0)); ym[b].append(r.mean())
        D=F+G+S
        for i in range(5):
            I=np.where(rng.random(48)<rng.random())[0]
            if len(I)==0: continue
            sd=np.linalg.slogdet(M*np.eye(len(I))+D[i][np.ix_(I,I)])[1]-len(I)*np.log(M); worst=[min(worst[0],sd),max(worst[1],sd/(len(I)*4/(2*M*M)))]
    print('M=%g pointwise det_E: min of ln det_E-|E|lnM = %.4f (>=0), max ratio to |E| 4/(2M^2) = %.3f (<=1)'%(M,worst[0],worst[1]))
    for b in betas:
        a=np.array(acc[b]);y=np.array(ym[b]); m=a.mean(0);e=a.std(0,ddof=1)/np.sqrt(nb); s=np.exp(4*m0*12)
        non=max(abs(m[q])/m[0] for q in range(1,13) if q%3)
        bad+=abs(m[12]/s/y.mean()-1)>1e-6 or min(m[q]/e[q] for q in (0,3,6,9,12))<5 or non>0.1 or worst[0]<-1e-9 or worst[1]>1
        pr=[m[3*N]/m[0]**(1-N/4)/m[12]**(N/4) for N in (1,2,3)]
        print(' beta=%.1f e^{4 mu0 Q}Z_Q/Z_0 Q=0,3..12: %s | Z_Q, 3 not | Q: max %.1e | Z_12/Z_YM = %.8f | Z_3N/chord: %s'%(b,' '.join('%.4f(%.4f)'%(m[q]/m[0],e[q]/m[0]) for q in (0,3,6,9,12)),non,m[12]/s/y.mean(),' '.join('%.3f'%p for p in pr)),flush=True)
print('RESULT beta '+('FAIL' if bad else 'PASS')); sys.exit(int(bad))
