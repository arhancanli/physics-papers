# certified shape and comb lines from the patches of program 1 (Fourier coefficients: |u_k - Ubar_k(delta)| <= r/2, since both conjugate halves share r)
import sys, os, json, numpy as np
FSR=35.2e9; KAP=2*np.pi*450e3
def bounds(U,h,r,fine=8):            # patch |delta|<=h : functions of x and coefficients, uniform
    N=U.shape[1]-1; M=fine*N; k=np.arange(N+1); x=np.pi*np.arange(M+1)/M; w=np.where(k==0,1.,2.); E=w[:,None]*np.cos(np.outer(k,x)); u=U[0]@E
    e=h*(w@abs(U[1]))+h*h*(w@abs(U[2]))+r+(w*k@abs(U[0]))*np.pi/(2*M)+1e-9; lo=np.maximum(abs(u)-e,0)**2; hi=(abs(u)+e)**2
    ce=h*abs(U[1])+h*h*abs(U[2])+r/2+1e-13; pl=np.maximum(abs(U[0])-ce,0)**2; ph=(abs(U[0])+ce)**2; pk=max(abs(u[0])-(h*(w@abs(U[1]))+h*h*(w@abs(U[2]))+r+1e-9),0)**2
    return x,lo,hi,pl,ph,pk
def lines(pl,ph,lev):         # largest m with p_mu>=lev*p_1 for 1<=mu<=m certified, and smallest m2 with p_mu<lev*p_1 for all mu>=m2 certified
    m=0
    while m+1<len(pl) and pl[m+1]>=lev*ph[1]: m+=1
    b=[i for i in range(1,len(ph)) if ph[i]>=lev*pl[1]]; return m,(max(b) if b else 0)
def fwhm(x,lo,hi,bg):         # |u|^2 crosses half of the peak
    a=[i for i in range(len(x)) if hi[i]<lo[0]/2]; b=[i for i in range(len(x)) if lo[i]>hi[0]/2]; return 2*x[max(b)] if b else 0.,2*x[min(a)]
def fs(p): return np.floor(1e15*p[0]/(2*np.pi*FSR)),np.ceil(1e15*p[1]/(2*np.pi*FSR))      # rounded outwards
if __name__=='__main__':
    T=[]
    for s in 'CDEABF':
        q=np.load('data/sweep_%s.npz'%s); T+=[(float(a),float(h),float(r),U) for a,h,r,U in zip(q['z0'],q['h'],q['r'],q['U'])]
    q=A=np.load('data/arc_fold.npz'); T+=[(float(Z[0]),float(h),float(r),U) for Z,h,r,U,sg in zip(q['Z'],q['h'],q['r'],q['U'],q['sign']) if sg<=0]; q=np.load('data/hopf_neck.npz'); T.append((float(q['z0'][0]),float(q['eta']),float(q['r'][0]),q['U'][0]))
    pk=1e9; out=0.; dec=True; mono=1e9; mm=[99,0]
    for z,h,r,U in T:
        x,lo,hi,pl,ph,p0=bounds(U,h,r); pk=min(pk,p0); out=max(out,hi[x>=.3-1e-12].max()); mm[0]=min(mm[0],lines(pl,ph,.5)[0]); mm[1]=max(mm[1],lines(pl,ph,.5)[1])
    print('RESULT shape: all',len(T),'patches of the curve (z from 4.25 to the fold): peak |u(0)|^2 >= %.3f'%pk,'; |u(x)|^2 <= %.3f for |x|>=0.3'%out,'; lines with at least half the power of line 1: |mu|<=m, m between',mm)
    o=[(float(h),float(r),U) for h,r,U,sg in zip(A['h'],A['r'],A['U'],A['sign']) if sg>0]; b=[bounds(U,h,r) for h,r,U in o]
    print('RESULT other branch:',len(o),'patches: peak |u(0)|^2 >= %.3f ; |u(x)|^2 <= %.3f for |x|>=0.3'%(min(x[5] for x in b),max(x[2][x[0]>=.3-1e-12].max() for x in b)))
    for z in (5.,6.,7.,8.,9.,9.6):
        zz,h,r,U=[t for t in T if abs(z-t[0])<=t[1]][0]; t=z-zz; V=np.array([U[0]+t*U[1]+t*t*U[2],0*U[0],0*U[0]]); x,lo,hi,pl,ph,p0=bounds(V,0.,r); print('z=%.2f |u(0)|^2 in [%.4f,%.4f] |u(pi)|^2 in [%.4f,%.4f] fwhm(rad) in [%.4f,%.4f] = [%.0f,%.0f] fs  lines>=1/2: |mu|<=%d..%d  >=1e-3: %d..%d  >=1e-6: %d..%d'%(z,lo[0],hi[0],lo[-1],hi[-1],*fwhm(x,lo,hi,0),*fs(fwhm(x,lo,hi,0)),*lines(pl,ph,.5),*lines(pl,ph,1e-3),*lines(pl,ph,1e-6)))
    for g in sys.argv[1:]:
        q=np.load(g); U=q['U']; h=float(q['h']); r=float(q['r']); x,lo,hi,pl,ph,p0=bounds(U,h,r,64); fw=fwhm(x,lo,hi,0); print('RESULT',g,'z0',float(q['z0']),'h',h,'peak >= %.2f'%p0,'|u|^2 <= %.3f for |x|>=0.3'%hi[x>=.3-1e-12].max(),'fwhm %.4f..%.4f rad = %.0f..%.0f fs'%(*fw,*fs(fw)),'lines>=1/2 of line 1: |mu|<=%d..%d'%lines(pl,ph,.5),'(total %d..%d, spectral width %.2f..%.2f THz)'%(*[2*m+1 for m in lines(pl,ph,.5)],*[(2*m)*FSR/1e12 for m in lines(pl,ph,.5)]),' >=1e-3: %d..%d >=1e-6: %d..%d'%(*lines(pl,ph,1e-3),*lines(pl,ph,1e-6)))
