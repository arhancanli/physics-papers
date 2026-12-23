# Fifth set (version 2): block (IV) and the rough count of Section "How small are lambda_0 and H_0".  Own diagonalisation by sectors (n_up, n_dn).
# usage: python3 five_blocks.py count | window
# count : eta_l from (kappa); the smallest slot l for which Section 11 leaves any a > 0, and the l that keeps half of a_*; the spectral norm N of the word D^(0)/lambda of
#         one slot, both letters at all pairs of times t' < t, on states of one block; then 4 eps_1 v_* <= 1/16 with v_* = 6, eps_1 >= 2 e^4 lambda N gives lambda <= 1/(768 e^4 N).
# window: levels, J_0 and alpha of block (IV); where the pair ends when u is changed; no pair without site energies or without repulsion (on a grid).
# Floating point.  An upper limit for what the written proof can give, not a value of lambda_0.
import sys, math, itertools, resource, numpy as np
rss=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
def guard():
    if rss()>400: print('STOP memory',rss()); sys.exit(3)
class Block:
    def __init__(s,name,t,e,u,v,E0=None):
        s.name,s.n,s.t,s.u,s.v=name,len(v),np.array(t,float)+np.diag(e),u,np.array(v,float); n=s.n
        s.conf=[[c for c in itertools.combinations(range(n),r)] for r in range(n+1)]; s.pos=[{c:i for i,c in enumerate(l)} for l in s.conf]; s.sec={}; s.E0=0.
        h=(n-1)//2; s.E0=s.sector(h,h)[0][0]; s.sec={}
    def ann(s,r):          # sum_i v_i c_i from r to r-1 electrons of one spin
        M=np.zeros((len(s.conf[r-1]),len(s.conf[r])))
        for j,c in enumerate(s.conf[r]):
            for k,i in enumerate(c): M[s.pos[r-1][c[:k]+c[k+1:]],j]+=(-1)**k*s.v[i]
        return M
    def kin(s,r):
        M=np.zeros((len(s.conf[r]),)*2)
        for j,c in enumerate(s.conf[r]):
            for k,i in enumerate(c):
                rest=c[:k]+c[k+1:]
                for w in range(s.n):
                    if w not in rest and s.t[w,i]: q=sum(z<w for z in rest); M[s.pos[r][rest[:q]+(w,)+rest[q:]],j]+=(-1)**(k+q)*s.t[w,i]
        return M
    def occ(s,r): return np.array([[1.*(i in c) for i in range(s.n)] for c in s.conf[r]])
    def ham(s,a,b):
        A,B=s.kin(a),s.kin(b); H=np.kron(A,np.eye(len(B)))+np.kron(np.eye(len(A)),B); i=np.arange(len(H)); H[i,i]+=(s.u*(s.occ(a)-.5)@(s.occ(b)-.5).T).ravel(); return H
    def sector(s,a,b,keep=True):
        if (a,b) in s.sec: return s.sec[a,b]
        if a<b:            # exchange of up and down: with the sign (-1)^(n_up n_dn) of the mode order
            w,V=s.sector(b,a,keep); V=V.reshape(len(s.conf[b]),len(s.conf[a]),-1).transpose(1,0,2).reshape(V.shape)*(-1)**(a*b)
        else: w,V=np.linalg.eigh(s.ham(a,b)); w=w-s.E0
        if keep: s.sec[a,b]=w,V
        return w,V
    def up(s,a,b,X):       # a_up X, X on the sector (a,b)
        return np.tensordot(s.ann(a),X.reshape(len(s.conf[a]),len(s.conf[b]),-1),(1,0)).reshape(-1,X.shape[-1])
    def dn(s,a,b,X):       # a_dn X with the sign (-1)^(n_up)
        return (-1)**a*np.einsum('ij,kjl->kil',s.ann(b),X.reshape(len(s.conf[a]),len(s.conf[b]),-1),optimize=True).reshape(-1,X.shape[-1])
    def numbers(s):
        h=(s.n-1)//2; fm=s.sector(h,h)[1][:,:1]; fp=s.sector(h+1,h+1)[1][:,:1]
        w,V=s.sector(h+1,h); x=s.dn(h+1,h+1,fp).ravel()@V                              # a_dn f+  in (h+1,h)
        F=V.T@(s.ann(h+1).T@fm.reshape(len(s.conf[h]),-1)).reshape(-1)                 # a*_up f- in (h+1,h)
        s.w,s.r=w,F*x                                                                    # rho_{up,dn}(s) = sum r exp(-w s)
        q=1/(w[:,None]+w[None,:]); s.k0=s.r@q@s.r; J0=4*s.k0
        w3,V3=s.sector(h,h+1); p=(s.up(h+1,h+1,fp).ravel()@V3)**2; w2,V2=s.sector(h-1,h); m=(s.up(h,h,fm).ravel()@V2)**2   # a_up f+ and a_up f-
        I=lambda a,wa,b,wb: a@(1/(wa[:,None]+wb[None,:]))@b
        s.J0=J0; s.al=4*(I(p,w3,p,w3)-2*I(p,w3,m,w2)+I(m,w2,m,w2))/J0; return J0,s.al
    def eta(s,l): S=s.w[:,None]+s.w[None,:]; return s.r@(-np.expm1(-S*l)/S**2)@s.r/(l*s.k0)
    def word(s,a,b):       # spectral data for D^(0): (a+1,b+1) -> (a,b)
        wf,Vf=s.sector(a,b); wi,Vi=s.sector(a+1,b+1); w1,V1=s.sector(a,b+1); w2,V2=s.sector(a+1,b)
        Q1=V1.T@s.up(a+1,b+1,Vi); P1=Vf.T@s.dn(a,b+1,V1); Q2=V2.T@s.dn(a+1,b+1,Vi); P2=Vf.T@s.up(a+1,b,V2); guard(); return wf,wi,w1,w2,P1,Q1,P2,Q2
    def norm10(s,W,l):     # log10 of the norm of int int_{t'<t} rho(t-t') [a_up(t) a_dn(t') - a_dn(t) a_up(t')], the time t integrated exactly, t-t' by Gauss-Legendre
        wf,wi,w1,w2,P1,Q1,P2,Q2=W; Om=wf[:,None]-wi[None,:]; aO=abs(Om); aO[aO<1e-9]=1e-9; S=l*(wf.max()+wi.max())/2; R=np.zeros(Om.shape)
        x,g=np.polynomial.legendre.leggauss(10); pan=max(3,int(3*l*max(1.,wf.max()/20)))
        for k in range(pan):
            for xx,gg in zip(x,g):
                z=l*(k+(xx+1)/2)/pan; rho=float(s.r@np.exp(-s.w*z)); Z=(P2*np.exp(-z*w2))@Q2; Z-=(P1*np.exp(-z*w1))@Q1
                Z*=l/2/pan*gg*rho; Z*=np.exp(np.where(Om>0,Om*l/2,Om*(z-l/2))+z*wi[None,:]-S); Z*=-np.expm1(-aO*(l-z)); Z/=aO; R+=Z
        guard(); return (S+math.log(np.linalg.norm(R,2)))/math.log(10)
def crosscheck(s,W,l,M=40):    # the same word by a double sum over both times with matrix products, no spectral formula in t
    wf,wi,w1,w2,P1,Q1,P2,Q2=W; x,g=np.polynomial.legendre.leggauss(M); R=0
    for i in range(M):
        t=l*x[i]/2; L=t+l/2
        for j in range(M):
            q=-l/2+L*(x[j]+1)/2; R=R+l/2*g[i]*L/2*g[j]*float(s.r@np.exp(-s.w*(t-q)))*np.exp(t*wf)[:,None]*((P2*np.exp((q-t)*w2))@Q2-(P1*np.exp((q-t)*w1))@Q1)*np.exp(-q*wi)[None,:]
    return math.log10(np.linalg.norm(R,2))
# the four blocks of the paper: t_ij, site energies e_i, u, contact v
def sym(n,d):
    t=np.zeros((n,n))
    for (i,j),z in d.items(): t[i,j]=t[j,i]=z
    return t
def I_(): return Block('(I)',sym(5,{(0,1):-1,(0,3):-1,(1,3):-.365,(0,2):1,(0,4):1,(2,4):.365}),[0]*5,1.2,[1,.5,.5,.5,.5])
def II(x): return Block('(II) U/t=%g'%x,sym(3,{(0,1):-1/x,(0,2):1/x}),[0]*3,-1.,[2,1,1])
def III(x): return Block('(III) U/t=%g'%x,sym(5,{(i,j):(-1/x if (i-j)%5 in (1,4) else 1/x) for i in range(5) for j in range(i)}),[0]*5,-1.,[1]*5)
def IV(u=265,en=1.):
    pi=[0,4,5,6,1,2,3]; d={(0,1):-64,(0,2):27,(0,3):-49,(1,2):-63,(1,3):10,(2,3):-54,(1,5):1,(1,6):35}; t=sym(7,d)
    for (i,j),z in d.items(): t[pi[i],pi[j]]=t[pi[j],pi[i]]=-z
    e=np.array([0,22,-59,-127,-22,59,127]); assert (t[np.ix_(pi,pi)]==-t).all() and (e[pi]==-e).all()
    return Block('(IV)',t/64,en*e/64,u/64,[1,-7/8,11/16,-.5,-7/8,11/16,-.5])
if sys.argv[1:]==['count']:
    # Y(q): Gauss-Legendre in each direction after p = pi f(s), f flat at both ends, where the integrand is singular (32 and 40 nodes are compared)
    qs=np.arange(.06,.1605,.0005)
    def Yq(M):
        x,g=np.polynomial.legendre.leggauss(M); z=(x+1)/2; w=15*g*z*z*(1-z)**2; c=np.cos(np.pi*z**3*(10-15*z+6*z*z)); l3=6-2*(c[:,None,None]+c[None,:,None]+c[None,None,:]); br=.5*(1/l3+1/(12-l3)); w3=w[:,None,None]*w[None,:,None]*w[None,None,:]
        return np.array([(np.sqrt(np.maximum(br-2*q+6*q*q,0))*w3).sum() for q in qs])
    Y=Yq(40); dY=abs(Y-Yq(32)).max()
    best=lambda al,eta: ((1-eta)*(.5-3*qs)-(1+al)*Y**2/(8*qs)).max()
    print('Y(0.11) = %.6f (certified <= 0.2519932), change with the number of nodes %.0e ; a_*(0) = %.4f, a_*(1) = %.4f'%(Y[100],dY,best(0,0),best(1,0)))
    def bis(f,lo,hi):
        for _ in range(100): m=(lo+hi)/2; lo,hi=(m,hi) if f(m)>0 else (lo,m)
        return hi
    for mk,x,far in ((I_,(),1),(II,(60,),0),(III,(60,),0),(III,(20,),0),(IV,(),0)):
        B=mk(*x); J0,al=B.numbers(); h=(B.n-1)//2; W=B.word(h,h); B.sec.clear(); a0=best(al,0)
        print('%s: J_0 = %.7f, alpha = %.6f, a_*(alpha) = %.4f, lowest odd level %.6f'%(B.name,J0,al,a0,B.w[0]))
        if not far and B.n<7: print('  check of the word at l = 2: 10^%.6f, by a double sum over both times 10^%.6f'%(B.norm10(W,2.),crosscheck(B,W,2.)))
        for nm,keep in (('any a > 0',0.),('half of a_*',.5)):
            et=bis(lambda z:best(al,z)-keep*a0,0,.9); l=bis(lambda z:B.eta(z)-et,.01,5000.); N=B.norm10(W,l); lam=-(math.log10(768)+4/math.log(10)+N)
            print('  %s: eta_l <= %.4f, slot l >= %.2f, norm of the word/lambda = 10^%.2f, condition excludes lambda above 10^%.2f'%(nm,et,l,N,lam),flush=True)
        if far:
            for l in (20.,55.): print('  at l = %g: norm 10^%.2f ; both letters at the same end, count of version 1: 10^%.2f'%(l,B.norm10(W,l),l/2*W[0].max()/math.log(10)))
        del B,W
    print('RESULT ok MB %.0f'%rss())
elif sys.argv[1:]==['window']:
    def levels(B,N,k=1):   # lowest levels with N <= 7 electrons, S_z = 0 or 1/2
        return np.linalg.eigvalsh(B.ham((N+1)//2,N//2))[:k]
    B=IV(); print('lowest levels for N = 0..6:',' '.join('%.4f'%(levels(B,N)[0]-B.E0) for N in range(7)),'; second level with N = 6: %.4f ; N = 7: %.6f %.6f'%(levels(B,6,2)[1]-B.E0,*(levels(B,7,2)-B.E0)))
    J0,al=B.numbers(); print('J_0 = %.8f, alpha = %.8f'%(J0,al)); fm=B.sector(3,3)[1][:,0].reshape(35,35)**2; fp=B.sector(4,4)[1][:,0].reshape(35,35)**2
    d=2*(fp.sum(1)@B.occ(4)-fm.sum(1)@B.occ(3)); print('added pair, electrons on site 0..6:',' '.join('%.3f'%z for z in d),'; sum %.6f ; largest part of the pair on one site: %.3f'%(d.sum(),d.max()/2)); del B
    def pair(u,en=1.): B=IV(u*64,en); a=[levels(B,N)[0] for N in range(8)]; return min(a[:6]+a[7:])-a[6]
    for u in (3.73,3.75,4.45,4.47): print('u = %.2f: distance from the lowest level with 6 electrons to the lowest of N = 0..5, 7: %+.5f'%(u,pair(u)))
    print('u = 0.5, 1, ..., 8: a pair only at u =',[.5*z for z in range(1,17) if pair(.5*z)>0]); print('without repulsion (u = 0): %+.1e'%pair(0.)); print('without site energies, u = 0.5, 1, ..., 8: largest value %+.5f'%max(pair(.5*z,0.) for z in range(1,17)))
    print('RESULT ok MB %.0f'%rss())
else: print('usage: count | window'); sys.exit(2)
