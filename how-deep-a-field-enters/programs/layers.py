# Weighted comparison, locking of layers, and the depth on small slabs, with an insulator and free fermions as controls. Floating point; no part of a proof.
import numpy as np, itertools, sys, time, resource
from scipy.optimize import minimize
rng=np.random.default_rng(7); t0=time.time(); bad=0
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>280: print("memory limit",m); sys.exit(3)
    return m
def say(name,ok,txt):
    global bad
    bad+=(not ok); print(("PASS " if ok else "FAIL ")+name+": "+txt,flush=True)
# two-dimensional slab: n layers (open) x ring L; whole Fock space, dense
def make(n,L):
    V=n*L; D=2**V; st=np.arange(D); S=[]
    for k in range(V):
        m=np.zeros((D,D)); o=st[(st>>k)&1==1]; m[o^(1<<k),o]=1; S.append(m)
    B=[]
    for x in range(n):
        for y in range(L):
            B.append((x*L+(y+1)%L,x*L+y,2,x))
            if x<n-1: B.append(((x+1)*L+y,x*L+y,1,x))
    return V,D,S,B
n,L=3,3; V,D,S,B=make(n,L); Nop=np.array([bin(x).count('1') for x in range(D)])
def H(A,mu): 
    h=np.diag(-mu*Nop.astype(complex))
    for (j,i,e,x),a in zip(B,A): t=np.exp(1j*a)*(S[j].T@S[i]); h-=t+t.conj().T
    return h
H0=H(np.zeros(len(B)),0).real; E=[]
vecs={}
for M in range(V+1):
    ix=np.where(Nop==M)[0]; w,u=np.linalg.eigh(H0[np.ix_(ix,ix)]); E.append(w[0]); v=np.zeros(D); v[ix]=u[:,0]*np.sign(u[:,0].sum()); vecs[M]=v
Mh=4; mu=(E[Mh+1]-E[Mh-1])/2; Hm=H(np.zeros(len(B)),mu).real; Em=E[Mh]-mu*Mh; psi=vecs[Mh]
say("mu is a supporting slope",np.linalg.eigvalsh(Hm)[0]>Em-1e-9,f"mu={mu:.3f}")
lay=lambda i:[i*L+y for y in range(L)]
O=[sum(S[k] for k in lay(i))/np.sqrt(L) for i in range(n)]
g=np.array([[ (O[i]@psi)@(O[j]@psi)/L for j in range(n)] for i in range(n)])
# Lemma 7, weighted comparison
def normal(v): return v/np.linalg.norm(v)
phi=normal(psi+normal(sum(O)@psi)); m=np.array([phi@(S[x]@phi) for x in range(V)]).real; exc_phi=phi@(Hm@phi)-Em
def marg(A,om,mm,ph):
    h=H(A,mu); v=np.array([om.conj()@(S[x]@om) for x in range(V)]); ex=(om.conj()@(h@om)).real-Em+ph
    return ex-.5*sum(abs(mm[i]*v[j]-np.exp(1j*a)*mm[j]*v[i])**2 for (j,i,e,x),a in zip(B,A))
w=9; wc=9
for it in range(40):
    A=rng.uniform(-np.pi,np.pi,len(B))*rng.choice([.05,.3,1]); h=H(A,mu); om=np.linalg.eigh(h)[1][:,0] if it%2 else None
    sgn=np.exp(1j*rng.uniform(-3,3,V)); prod=np.ones(1,complex)
    for x in reversed(range(V)): th=rng.uniform(0,np.pi); prod=np.kron(prod,np.array([np.cos(th/2),np.sin(th/2)*sgn[x]]))
    o2=prod if om is None else normal(om+normal(sum(sgn[x]*S[x] for x in range(V))@om))
    w=min(w,marg(A,o2,m,exc_phi)); wc=min(wc,marg(A,o2,12*m,exc_phi))
say("Lemma 7, weighted comparison",w>-1e-9,f"40 states, m from {m.min():.3f} to {m.max():.3f}, smallest margin {w:.4f}"); say("control weights 12 m must fail",wc<-1e-3,f"{wc:.2f}")
# double commutator, and the energies of X_p Psi in Lemma 8
w=9; X=Hm-Em*np.eye(D)
for it in range(40):
    f=rng.normal(size=V)+1j*rng.normal(size=V); Sf=sum(f[x]*S[x] for x in range(V)); a=Sf@psi; b=Sf.conj().T@psi
    w=min(w,18*(abs(f)**2).sum()-((a.conj()@X@a)+(b.conj()@X@b)).real)
say("double commutator <= 18 sum |f|^2",w>0,f"smallest margin {w:.2f}")
V2,D2,Sm,B2=make(2,3) ; N2=np.array([bin(x).count('1') for x in range(D2)])
h2=sum(-(Sm[j].T@Sm[i]+Sm[i].T@Sm[j]) for (j,i,e,x) in B2); ix=np.where(N2==2)[0]; q=np.linalg.eigh(h2[np.ix_(ix,ix)]); p2=np.zeros(D2); p2[ix]=q[1][:,0]
e2=[np.linalg.eigvalsh(h2[np.ix_(np.where(N2==M)[0],np.where(N2==M)[0])])[0] for M in range(7)]; mu2=(e2[3]-e2[1])/2; X2=h2-np.diag(mu2*N2)-(e2[2]-2*mu2)*np.eye(D2)
Sp=sum(np.exp(-2j*np.pi*y/3)*Sm[y] for y in range(3))/np.sqrt(3); s=Sp@p2; c=Sp.conj().T@p2
a_,c_=(abs(s)**2).sum(),(abs(c)**2).sum(); u_,v_=(s.conj()@X2@s).real,(c.conj()@X2@c).real
Xp=np.kron(c,s); full=(c.conj()@X2@c).real*a_+c_*(s.conj()@X2@s).real
M1=Xp.reshape(D2,D2); en=(np.vdot(M1,X2@M1)+np.vdot(M1,M1@X2.T)).real
say("Lemma 8, energy of X_p Psi is u c + v a",abs(en-(u_*c_+v_*a_))<1e-10,f"value {en:.5f}; the other pairing u a + v c would be = {u_*a_+v_*c_:.5f}")
# Lemma 9 in two dimensions: a line of L bonds, the same proof gives 24/L
w=max(abs(g[i,j]*g[k,j+1]-g[k,j]*g[i,j+1]) for i in range(n) for k in range(n) for j in range(n-1)); say("Lemma 9, locking",w<=24/L,f"{w:.5f} <= {24/L:.2f} (weak test: the bound is far from the value)")
# depth: exact layer fields; superfluid, insulator (no mobile particle), and a normal metal (free fermions, n x L x L)
blk=[np.where(Nop==M)[0] for M in range(V+1)]; T2=[[sum(S[j].T@S[i] for (j,i,e,x) in B if e==2 and x==l)[np.ix_(b,b)] for l in range(n)] for b in blk]
T1=[sum(S[j].T@S[i]+S[i].T@S[j] for (j,i,e,x) in B if e==1)[np.ix_(b,b)] for b in blk]
def Dlay(a):
    lo=9.
    for M in (3,4,5,6):      # the other particle numbers are higher for these weak fields; checked once below
        h=-T1[M]-mu*M*np.eye(len(blk[M])); h=h.astype(complex)
        for l in range(n): t=np.exp(1j*a[l])*T2[M][l]; h-=t+t.conj().T
        lo=min(lo,np.linalg.eigvalsh(h)[0])
    return lo-Em
at=np.array([.3,-.1,.2]); A_=np.array([at[x] if e==2 else 0. for (j,i,e,x) in B]); say("blocks agree with the whole space",abs(Dlay(at)-(np.linalg.eigvalsh(H(A_,mu))[0]-Em))<1e-9,f"D = {Dlay(at):.6f}")
def depth(Df,n,g2,Hf,ar):
    def F(a): b=np.diff(a); return -((Hf/g2)*b.sum()-Df(a)/ar-(b*b).sum()/(2*g2))
    best=min((minimize(F,x0,method='BFGS',options={'gtol':1e-7}) for x0 in (np.zeros(n),Hf*(np.arange(n)-(n-1)/2))),key=lambda r:r.fun)
    return (best.x[-1]-best.x[0])/(Hf*(n-1)),-best.fun
r=[(g2,depth(Dlay,n,g2,.05,L)[0],depth(lambda a:0.,n,g2,.05,L)[0]) for g2 in (.5,2.,8.)]
say("bosons 3x3: entered flux / full flux",all(x[1]<.95 and x[2]>.999 for x in r),"; ".join(f"g2={x[0]}: {x[1]:.3f} (insulator {x[2]:.3f})" for x in r))
P=[depth(Dlay,n,2.,h,L)[1] for h in (.02,.04,.06,.08,.12)]; say("P(kH)>=k^2 P(H) and convex",P[1]>=4*P[0]-1e-9 and P[2]>=9*P[0]-1e-9 and P[3]>=4*P[1]-1e-9 and P[0]+P[2]>=2*P[1]-1e-9,f"ratios {P[1]/P[0]:.4f} {P[2]/P[0]:.4f} {P[3]/P[1]:.4f}")
def metal(n,K=24):
    k=2*np.pi*(np.arange(K)+.5)/K; T=-(np.eye(n,k=1)+np.eye(n,k=-1)); fill=.5
    def en(a):
        e=(T[None]+np.einsum('ij,kj->kij',np.eye(n),-2*np.cos(k[:,None]+np.asarray(a)[None])))
        w=np.linalg.eigvalsh(e)[:,None,:]-2*np.cos(k)[None,:,None]-(-.7); return np.minimum(w,0).sum()/K**2
    e0=en(np.zeros(n)); return lambda a: en(a)-e0
def quad(Df,n,g2):      # linear response: entered flux for H -> 0 from the second derivative
    h=.02; Q=np.zeros((n,n)); I=np.eye(n)
    for i in range(n):
        for j in range(i,n): Q[i,j]=Q[j,i]=(Df(h*(I[i]+I[j]))+Df(-h*(I[i]+I[j]))-Df(h*(I[i]-I[j]))-Df(-h*(I[i]-I[j])))/(4*h*h)
    G=np.diff(np.eye(n),axis=0); K=Q+G.T@G/g2; l=G.sum(0)/g2; a=np.linalg.lstsq(K+1e-9*np.eye(n),l,rcond=None)[0]; return (a[-1]-a[0]),Q
def ell(n,x): q=(2+x-np.sqrt((2+x)**2-4))/2; return (q-q**n)/((1-q)*(1+q**n))
out=[]
for nn in (4,8,16):
    d=quad(metal(nn),nn,.5)[0]/2; rig=quad(lambda a:.25*(np.asarray(a)**2).sum(),nn,.5)[0]/2; out.append((nn,d,rig,ell(nn,.25),(nn-1)/2))
say("normal metal (free fermions): the field enters, depth grows with n",all(o[1]>.9*o[4] for o in out),"; ".join(f"n={o[0]}: metal {o[1]:.2f}, full {o[4]:.1f}" for o in out))
say("rigid layers: depth = l_n(s) and stays bounded",all(abs(o[2]-o[3])<1e-5 for o in out) and out[2][2]<.25**-.5,"; ".join(f"n={o[0]}: {o[2]:.4f}, formula {o[3]:.4f}" for o in out))
print(f"time {time.time()-t0:.0f} s, peak {mem():.0f} MB"); print("RESULT: FAILED" if bad else "RESULT: all passed"); sys.exit(1 if bad else 0)
