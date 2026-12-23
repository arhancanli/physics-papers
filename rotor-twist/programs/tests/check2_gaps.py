# Second internal check, own exact diagonalisation, written without looking at the other programs. Units J=1, E_C=r (U=2r).
# H = r sum n^2 - (1/2) sum_b (e^{-iA_b} u_x u_y^* + h.c.); all graphs; S = largest degree.  Expected memory < 250 MB; stops itself at 600 MB.
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sla, resource, sys, time, math
t0=time.time(); rng=np.random.default_rng(20261223)
def mem():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>600: print('STOP memory',m); sys.exit(1)
    return m
def ring(L): return L,[(i,(i+1)%L) for i in range(L)]
def torus(L,M):
    e=[]
    for a in range(L):
        for b in range(M): e+= [(a*M+b,((a+1)%L)*M+b),(a*M+b,a*M+(b+1)%M)]
    return L*M,e
def KN(n): return n,[(i,j) for i in range(n) for j in range(i)]
def cube(): return 8,[(i,i^(1<<k)) for i in range(8) for k in range(3) if not i>>k&1]
def star(k): return k+1,[(0,i) for i in range(1,k+1)]
def basis(n,cut,N):                      # integer codes, base 2cut+1, built site by site with a bound on the partial charge
    codes=np.zeros(1,np.int64); tot=np.zeros(1,np.int64); B=2*cut+1
    for s in range(n):
        codes=np.concatenate([codes*B+(c+cut) for c in range(-cut,cut+1)]); tot=np.concatenate([tot+c for c in range(-cut,cut+1)])
        if N is not None:
            ok=np.abs(tot-N)<=cut*(n-1-s); codes,tot=codes[ok],tot[ok]
    codes.sort(); dig=np.empty((len(codes),n),np.int8); c=codes.copy()
    for s in range(n-1,-1,-1): dig[:,s]=c%B-cut; c//=B
    return codes,dig,B
class Sys:
    def __init__(s,g,cut,N):
        s.n,s.e=g; s.cut=cut; s.codes,s.dig,s.B=basis(s.n,cut,N); s.dim=len(s.codes)
        s.n2=(s.dig.astype(np.float64)**2).sum(1); s.pw=[s.B**(s.n-1-i) for i in range(s.n)]; s.hop=[]
        for (x,y) in s.e:
            ok=np.nonzero((s.dig[:,x]<cut)&(s.dig[:,y]>-cut))[0]
            s.hop.append((np.searchsorted(s.codes,s.codes[ok]+s.pw[x]-s.pw[y]).astype(np.int32),ok.astype(np.int32)))
        s.zero=int(np.searchsorted(s.codes,sum(cut*p for p in s.pw)))
    def H(s,r,A=None):
        ph=np.ones(len(s.e)) if A is None else np.exp(-1j*np.asarray(A))
        R=np.concatenate([h[0] for h in s.hop]); C=np.concatenate([h[1] for h in s.hop])
        D=np.concatenate([-.5*ph[i]*np.ones(len(h[0])) for i,h in enumerate(s.hop)])
        U=sp.csr_matrix((D,(R,C)),shape=(s.dim,s.dim)); return (U+U.conj().T+sp.diags(r*s.n2)).tocsr()
    def low(s,r,A=None,k=2):
        H=s.H(r,A)
        if s.dim<=400: return np.linalg.eigvalsh(H.toarray())[:k]
        return np.sort(sla.eigsh(H,k=k,which='SA',tol=1e-10,ncv=24 if s.dim<1e5 else 16)[0])
def deg(g): return max(sum(v in e for e in g[1]) for v in range(g[0]))
bad=0
# ---- 1. gap at zero field: charge 1 and 2 against Delta, 2 Delta; neutral against 2 Delta
print('1 GAP ratios (charge1/D, charge2/2D, neutral/2D), must be >=1')
for name,g,cut in [('K3',KN(3),5),('K4',KN(4),3),('K5',KN(5),3),('K6',KN(6),2),('K7',KN(7),1),('cube',cube(),1),('star5',star(5),2),('ring5',ring(5),3),('ring7',ring(7),1),('3x3',torus(3,3),1)]:
    S=deg(g); s0,s1,s2=[Sys(g,cut,N) if not(cut==2 and name=='3x3' and N>0) else None for N in (0,1,2)]; out=[]
    for f in ([1.0005,1.02,1.1,1.5,4.] if s0.dim<1e5 else [1.0005,1.1]):
        r=S*f; D=math.sqrt(r*(r-S)); e=s0.low(r); q=[(e[1]-e[0])/(2*D)]
        if s1: q=[(s1.low(r)[0]-e[0])/D,(s2.low(r)[0]-e[0])/(2*D)]+q
        bad+= min(q)<1; out.append(f'{f}:'+'/'.join('%.3f'%v for v in q))
    print(' ',name,'cut',cut,'dim',s0.dim,' '.join(out),flush=True); mem()
# ---- 2. probability of winding, T=0 and T>0, against beta*eta (one direction), minimum over kappa
def eta(r,L,d,V):
    kk=np.linspace(1e-4,math.acosh(r/2-d+1)*(1-1e-6),4000); lam=2*(np.cosh(kk)+d-1)/r
    return np.min(L**(d-1)*np.exp(-kk*(L-1))/(1-lam))        # per direction; eta_L of the paper = d times this
print('2 WINDING Prob/(bound) for one direction, must be <=1; energies E,F against the theorem')
for name,L,d,cut in [('ring',3,1,4),('ring',4,1,3),('ring',5,1,2),('ring',6,1,1)]:
    g=ring(L); s=Sys(g,cut,0); w=[]; wT=[]; ce=[]; cF=[]; n=9
    for r in (2.05,2.3,3.,5.):
        et=eta(r,L,1,L); phis=2*np.pi*np.arange(n)/n; ed=[]
        for p in phis:
            A=np.zeros(len(g[1])); A[-1]=p; ev,U=np.linalg.eigh(s.H(r,A).toarray()); ed.append((ev,np.abs(U[s.zero])**2))
        for b in (.3,1.,3.,1/(4*et)):
            z=np.array([(q*np.exp(-b*(ev-ed[0][0][0]))).sum() for ev,q in ed]); w.append((1-z.mean()/z[0])/(b*et))
        A=np.zeros(L); A[-1]=np.pi; ce.append((s.low(r,A)[0]-ed[0][0][0])/(4*math.log(2)*(L+1)*et)); assert ed[0][1][0]>=2.**-L
        if L<=4:
            full=Sys(g,3 if L==3 else 2,None); evs=[]
            for p in list(phis)+[np.pi]:
                A[-1]=p; evs.append(np.linalg.eigvalsh(full.H(r,A).toarray()))
            for T in (8*et,16*et,2.):
                z=np.array([np.exp(-(e-evs[0][0])/T).sum() for e in evs]); wT.append((1-z[:-1].mean()/z[0])/(2*et/T))
                if T>=8*et: cF.append(-T*math.log(z[-1]/z[0])/(6*et))
    print(' ',name,L,'T=0 max %.4f'%max(w),'T>0 max',np.round(max(wT),4) if wT else '-','| E cost/bound max %.4f'%max(ce),'F',np.round(max(cF),4) if cF else '-'); bad+=max(w+wT+ce+cF)>1
g=torus(3,3); s=Sys(g,1,0); out=[]; cut_b=lambda p,q:[(p if (i%2==0 and i//6==2) else 0)+(q if (i%2==1 and (i//2)%3==2) else 0) for i in range(18)]
for r in (4.05,5.,8.):
    et=eta(r,3,2,9); H0=s.H(r); e0=s.low(r)[0]; v=np.zeros(s.dim,complex); v[s.zero]=1
    for b in (.5,1/(4*et*2)):
        z=np.array([sla.expm_multiply(-b*(s.H(r,cut_b(p,0))-e0*sp.identity(s.dim)),v)[s.zero].real for p in 2*np.pi*np.arange(5)/5]); out.append((1-z.mean()/z[0])/(b*et))
    ce=max((s.low(r,cut_b(p,q))[0]-e0)/(4*math.log(2)*10*2*et) for p,q in [(np.pi,np.pi),(np.pi,0),(2.,-1.),(np.pi,1.5)]); out.append(ce)
print('  3x3 cut1 Prob ratios and E cost ratios',np.round(out,5)); bad+=max(out)>1; mem()
# ---- 3. E_N(phi) >= E_N(0) in every charge sector, so charge gap at every twist >= |N| Delta - cost
m=9
for N in (0,1,2):
    s=Sys(g,1,N); m=min(m,min(s.low(5.,cut_b(p,q))[0]-s.low(5.)[0] for p,q in [(np.pi,np.pi),(1.,2.),(np.pi,0)]))
print('3 min over sectors and twists of E_N(phi)-E_N(0) = %.3e (>=0)'%m); bad+=m<-1e-9
# ---- 4. truncated correlations with free time ends: <AB>-<A><B> <= (number of crossing pairings) g^2 <= (k+k')! g^2
print('4 Lemma 8.4(b), free ends, random monomials'); worst={}; neg={True:0,False:0}; num={True:0,False:0}
for name,gr,cut in [('ring4',ring(4),2),('K4',KN(4),2),('star3',star(3),2)]:
    s=Sys(gr,cut,None); n=s.n
    def shift(m):
        nd=s.dig+np.asarray(m); ok=np.nonzero((np.abs(nd)<=cut).all(1))[0]; return np.searchsorted(s.codes,s.codes[ok]+int(np.dot(m,s.pw))),ok
    def ap(m,v): o=np.zeros_like(v); a,b=shift(m); o[a]=v[b]; return o
    for r in (deg(gr)*1.02,deg(gr)*2.,.7*deg(gr)):
        ev,U=np.linalg.eigh(s.H(r).toarray()); E=lambda t,v:U@(np.exp(-t*(ev-ev[0]))*(U.T@v)); z=np.zeros(s.dim); z[s.zero]=1.
        for Th,t in ((3.,.0),(3.,.1),(3.,.6),(.5,.3),(3.,2.)):
            v=E(Th,z); Et=E(t,v); Z=v@Et; I=np.eye(n,dtype=int)
            G=max(ap(I[x],v)@E(t,ap(I[y],v))/Z for x in range(n) for y in range(n))
            for k,kk in ((1,1),(1,2),(2,2)):
                for _ in range(6):
                    mA=sum(I[rng.integers(n)]-I[rng.integers(n)] for _ in range(k)); mB=sum(I[rng.integers(n)]-I[rng.integers(n)] for _ in range(kk)); adj=(k==kk and _%2==0); mB=-mA if adj else mB
                    ka,kb=np.abs(mA).sum()//2,np.abs(mB).sum()//2
                    if ka*kb==0: continue
                    vA=ap(mA,v); vB=ap(-mB,v); AB=vA@E(t,vB)/Z; Aa=vA@Et/Z; Bb=Et@ap(-mB,v)/Z
                    f=math.factorial; q=(AB-Aa*Bb)/(G*G); worst[(ka,kb)]=max(worst.get((ka,kb),0),q/(f(ka+kb)-f(ka)*f(kb))); neg[adj]+= (AB-Aa*Bb)< -1e-9; num[adj]+=1  # the paper states the sign only for B=A^* (adj)
print('  largest ratio to crossing pairings by degree',{k:round(float(v),4) for k,v in worst.items()}); bad+=max(worst.values())>1+1e-9; mem()
print('  negative truncated correlation: B=A^*:',neg[True],'of',num[True],'; other B (not claimed in the paper):',neg[False],'of',num[False]); bad+=neg[True]
# ---- 5. Theorem 2.5: every gauge field, r = 4*degree*1.0005, minimise over A by random descent
print('5 GAP for gauge fields, ratio to (r/2)(1+sqrt(1-4S/r)), >=1')
for name,gr,cut in [('ring3',ring(3),3),('ring4',ring(4),3),('K4',KN(4),2),('K5',KN(5),2),('3x3',torus(3,3),1)]:
    S=deg(gr); r=4*S*1.0005; D=(r/2)*(1+math.sqrt(1-4*S/r)); s0,s1=Sys(gr,cut,0),Sys(gr,cut,1)
    def f(A): e=s0.low(r,A); return min((e[1]-e[0])/(2*D),(s1.low(r,A)[0]-e[0])/D)
    A=np.zeros(len(gr[1])); best=f(A); b0=best
    for it in range(60 if s0.dim<3000 else 12):
        B=A+rng.normal(size=len(A))*(2. if it%3==0 else .4); q=f(B)
        if q<best: best,A=q,B
    print('  %s A=0: %.4f  minimum found %.4f'%(name,b0,best)); bad+=best<1
print('RESULT' if not bad else 'FAILED','violations',bad,'time %.0f s'%(time.time()-t0),'mem %.0f MB'%mem())
sys.exit(1 if bad else 0)
