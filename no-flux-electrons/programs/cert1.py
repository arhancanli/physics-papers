# Program 1: rigorous enclosures for a block of n = 7 sites, real hopping, energies +-e, uniform repulsion U.
# Input: integers over a power of two.  All matrix entries are exact doubles; every product is bounded a priori (|fl(AB)-AB| <= g_m |A||B|, m = number of
# additions+1, u = 2^-53, valid for every order of summation); all bounds are multiplied by 1.001 for the few operations on the bounds themselves.
import numpy as np, itertools, sys, json, resource
u=2.**-53
def gm(m): return m*u/(1-m*u)
def nF(X): return 1.001*np.sqrt((X*X).sum())
par=json.load(open(sys.argv[1])); CTRL=sys.argv[2] if len(sys.argv)>2 else ''
# controls that must end with FAIL: noise (error of the coefficient vectors set to 0.1), U (0.9 U), contact (Delta > 1)
if CTRL=='U': par['U']=par['U']*9//10
if CTRL=='contact': par['v']=par['v_control']
def need(ok,why):
    if not bool(ok): print('RESULT program 1 FAIL:',why); sys.exit(1)
q=par['den']; n=7; U=par['U']/q; v=np.array(par['v'],float)/par['vden']
T=np.zeros((n,n)); x=[z/q for z in par['x']]
def put(a,b,t): T[a,b]=T[b,a]=t
for j in range(3): put(0,1+j,x[j]); put(0,4+j,-x[j]); T[1+j,1+j]=x[3+j]; T[4+j,4+j]=-x[3+j]
k=6
for i in range(3):
    for j in range(i+1,3): put(1+i,1+j,x[k]); put(4+i,4+j,-x[k]); put(1+i,4+j,x[k+1]); put(4+i,1+j,-x[k+1]); k+=2
s=[0,4,5,6,1,2,3]; assert (T[np.ix_(s,s)]==-T).all() and (v[s]==v).all(); print('sigma T sigma = -T and sigma v = v: exact; largest |T_xy|',abs(T-np.diag(np.diag(T))).max())
def conf(a): return sorted(sum(1<<i for i in c) for c in itertools.combinations(range(n),a))
def one(a):
    L=conf(a); ix={m:i for i,m in enumerate(L)}; K=np.zeros((len(L),)*2); O=np.array([[(m>>y)&1 for m in L] for y in range(n)],float)
    for j,m in enumerate(L):
        for y in range(n):
            if m>>y&1:
                m1=m^(1<<y); s1=bin(m&((1<<y)-1)).count('1')
                for w in range(n):
                    if not m1>>w&1 and T[w,y]!=0: K[ix[m1|1<<w],j]+=-T[w,y]*(-1)**(s1+bin(m1&((1<<w)-1)).count('1'))
    assert (K==K.T).all(); return K,O
def ann(a,y):
    L=conf(a); ix={m:i for i,m in enumerate(conf(a-1))}; M=np.zeros((len(ix),len(L)))
    for j,m in enumerate(L):
        if m>>y&1: M[ix[m^(1<<y)],j]=(-1)**bin(m&((1<<y)-1)).count('1')
    return M
class Sec: pass
def sector(a,b,keep=False):
    A,O1=one(a); B,O2=one(b); D=U*((O1-.5).T@(O2-.5)); da,db=D.shape; N=da*db
    H=np.kron(A,np.eye(db))+np.kron(np.eye(da),B); H[np.arange(N),np.arange(N)]+=D.ravel(); w,V=np.linalg.eigh(H); del H
    V3=V.reshape(da,db,N); X=np.einsum('ij,jkl->ikl',A,V3)+np.einsum('jk,ikl->ijl',B,V3)+D[:,:,None]*V3-V3*w[None,None,:]; R=X.reshape(N,N)
    hab=np.sqrt(abs(A).sum(1).max())**2+abs(B).sum(1).max()+abs(D).max()+abs(w).max()     # bound of || |H| || + ||Lambda||
    rho=nF(R)+gm(da+db+5)*hab*nF(V)
    G=np.zeros((N,N)); c=35
    for i in range(0,N,c): G+=V[i:i+c].T@V[i:i+c]
    G[np.arange(N),np.arange(N)]-=1; dl=nF(G)+gm(c+N//c+3)*nF(V)**2
    S=Sec(); S.a,S.b,S.w,S.dl=a,b,w,dl; S.eps=1.001*(rho+dl*(hab+rho)); S.V=V if keep else None; S.N=N; return S
print('sector: lowest approximate level, bound of the error of every level (the 8 sectors with N <= 7 and S_z = 0 or 1/2; N > 7 by particle-hole symmetry, larger S_z by spin rotation)')
S={}; 
for a,b in ((0,0),(1,0),(1,1),(2,1),(2,2),(3,2),(3,3),(4,3)): S[a,b]=sector(a,b,keep=a==3 and b in(2,3) or a==4)
S44=sector(4,4,keep=True); g=S[3,3]; E0=g.w[0]; e0=g.eps
low=min([S[k].w[0]-S[k].eps for k in S if k!=(3,3)]+[g.w[1]-g.eps]); Gam=low-(E0+e0)
for k in S: print(k,'%.6f +- %.1e'%((S[k].w[1] if k==(3,3) else S[k].w[0])-E0,S[k].eps+e0),'(second level)' if k==(3,3) else '')
print('E0 %.9f ; Gamma >= %.8f'%(E0,Gam-1e-12));  need(all(np.isfinite([S[k].eps,S[k].dl,*S[k].w]).all() for k in S) and np.isfinite(S44.eps),'a level or its error is not finite'); need(Gam>0,'no gap')
f=g.V[:,0].reshape(35,35); fp=S44.V[:,0].reshape(35,35)
# distance of the computed vector from the exact unit eigenvector (sign chosen)
def dist(S): return 1.5*S.eps/(S.w[1]-S.w[0]-2*S.eps)+S.dl
ef,efp=dist(g),dist(S44)
Sp=sum(ann(4,y).T@f@ann(3,y).T for y in range(n)); s2=nF(Sp)**2; print('S^2 of the ground vector <= %.1e, error of the vectors %.1e %.1e'%((np.sqrt(s2)+7*ef+1e-12)**2,ef,efp)); need((np.sqrt(s2)+7*ef+1e-12)**2<2 and np.isfinite(efp),'spin 0 not proved')
# pair functions
C4=[ann(4,y) for y in range(n)]; C3=[ann(3,y) for y in range(n)]; s7,s5=S[4,3],S[3,2]
uu=sum(v[y]*C4[y].T for y in range(n))@f; dd=fp@sum(v[y]*C4[y].T for y in range(n)); mm=f@sum(v[y]*C3[y].T for y in range(n))
cu,cd,cm=(uu.ravel()@s7.V),(dd.ravel()@s7.V),(mm.ravel()@s5.V); w7=s7.w-E0; w5=s5.w-E0; nv=1.001*np.sqrt((v*v).sum()); s1=1.001*abs(v).sum()
eu=nv*ef+nv*s7.dl+1e-12*s1; ed=nv*efp+nv*s7.dl+1e-12*s1; em=nv*ef+nv*s5.dl+1e-12*s1      # errors of the coefficient vectors (norm)
if CTRL=='noise': eu=ed=em=.1
def I(p,wp,r,wr): return float((p/(wp[:,None]+wr[None,:])@r).sum()) if False else float(np.dot(p@(1/(wp[:,None]+wr[None,:])),r))
rr=cu*cd; G=cu*cu; M=cm*cm
def err(e1,e2,Ga,es,e3,e4,Gb,et):
    # | int f g - int f~ g~ | for f=<a1,e^{-sH}a2>, |a_i|<=nv ; |f|<=nv^2 e^{-s Ga}, |f-f~| <= e^{-s Ga}( nv(e1+e2) + s nv^2 es )
    z=Ga+Gb; return 1.01*(nv**2*(nv*(e1+e2)/z+nv**2*es/z**2)+nv**2*(nv*(e3+e4)/z+nv**2*et/z**2))
g7=min(s7.w[0]-s7.eps-E0-e0,w7[0]); g5=min(s5.w[0]-s5.eps-E0-e0,w5[0]); E7=s7.eps+e0; E5=s5.eps+e0; fl=lambda z:1e-12*z   # 1e-12 > 4*N*u: rounding of the double sums, relative to sums of absolute values
Irr,eIrr=I(rr,w7,rr,w7),err(eu,ed,g7,E7,eu,ed,g7,E7)+fl(I(abs(rr),w7,abs(rr),w7)); Igg,eg=I(G,w7,G,w7),err(eu,eu,g7,E7,eu,eu,g7,E7); Igm,egm=I(G,w7,M,w5),err(eu,eu,g7,E7,em,em,g5,E5); Imm,emm=I(M,w5,M,w5),err(em,em,g5,E5,em,em,g5,E5)
J0,eJ=4*Irr,4*eIrr; X=4*(Igg-2*Igm+Imm); eX=4*(eg+2*egm+emm)+fl(4*(Igg+2*Igm+Imm))
Dl,Du=(X-eX)/(J0+eJ)-1e-12,(X+eX)/(J0-eJ)+1e-12
print('J_0 = %.8f +- %.1e ; J_0 Delta = %.8f +- %.1e ; Delta in [%.6f, %.6f]'%(J0,eJ,X,eX,Dl,Du))
need(np.isfinite([Gam,J0,eJ,X,eX,Dl,Du]).all(),'a number is not finite'); need(J0-eJ>0,'J_0 > 0 not proved'); need(eJ<1e-2*J0,'enclosure of J_0 too wide'); need(Dl>-1e-3 and Du<1,'Delta < 1 not proved')
rd=lambda z,k,up: (np.ceil if up else np.floor)(z*10.**k)/10.**k      # bounds rounded to the safe side
print('RESULT program 1 OK gap >= %.5f Delta <= %.6f J_0 >= %.6f MB %.0f'%(rd(Gam-1e-12,5,0),rd(Du,6,1),rd(J0-eJ,6,0),resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
