# tests_lemma.py: numerical tests of Lemmas 9.1 and 10.1 and the proof of Lemma 10.1 (floating point), with controls that must fail.
# Conventions: H_A=-sum_b hop_b, d_j=sum_x conj(u_j(x)) S^-_x, H(z)=H_A-sum l_j(conj(z_j)d_j+h.c.)+sum l_j|z_j|^2.
# Filter chi(w)=e^2/(e^2+w^2) (time kernel (e/2)exp(-e|s|)), Y: multiplier i(1-chi)/w=i w/(e^2+w^2).
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(20261223)
def mem(): 
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>550: print('STOP memory',m); sys.exit(1)
    return m
def lattice(shape):
    sites=list(itertools.product(*[range(n) for n in shape])); ix={s:i for i,s in enumerate(sites)}; bonds=[]
    for s in sites:
        for mu,n in enumerate(shape):
            t=list(s); t[mu]=(t[mu]+1)%n; bonds.append((ix[s],ix[tuple(t)],mu))      # n=2: double bond, as on the torus
    return len(sites),bonds
def ops(V):
    N=2**V; S=[]
    for x in range(V):
        M=np.zeros((N,N)); idx=np.arange(N); up=idx[(idx>>x)&1==1]; M[up^(1<<x),up]=1; S.append(M)   # S^- : bit 1 -> 0
    return S
def system(shape,A,scale=1.,delta=0.):
    V,bonds=lattice(shape); S=ops(V); N=2**V; H=np.zeros((N,N),complex); Lap=np.zeros((V,V),complex)
    for (x,y,mu),a in zip(bonds,A):
        h=np.exp(1j*a)*S[x].T@S[y]; H-=scale*(h+h.conj().T)
        if delta:
            sz=lambda i:np.diag(((np.arange(N)>>i)&1)-.5); H+=delta*sz(x)@sz(y)
        Lap[x,x]+=1; Lap[y,y]+=1; Lap[x,y]-=np.exp(1j*a); Lap[y,x]-=np.exp(-1j*a)
    l,u=np.linalg.eigh(Lap); ch=np.array([bin(i).count('1') for i in range(N)]); E,W=np.linalg.eigh(H+np.pi*np.e*np.diag(ch)); E=E-np.pi*np.e*np.real(np.einsum('ki,k,ki->i',W.conj(),ch,W)); o=np.argsort(E); return V,bonds,S,H,l,u,E[o],W[:,o]   # joint eigenvectors with the charge
def gibbs(E,T): p=np.exp(-(E-E[0])/T); Z=p.sum(); return p/Z, E[0]-T*np.log(Z)
s_ent=lambda v:(v+1)/2*np.log((v+1)/2)-((v-1)/2*np.log((v-1)/2) if v>1 else 0)
tw=lambda w,T:np.where(np.abs(w)<1e-9,1/(2*T),np.tanh(w/2/T)/np.where(np.abs(w)<1e-9,1,w))       # tanh(w/2T)/w

# ---- Test 1: literal complex pointer, one mode, U=U2 U1, blocks of the conserved charge
def literal(shape,A,T,j,e,v0,zetas,N=24):
    V,bonds,S,H,l,u,E,W=system(shape,A); P,FA=gibbs(E,T); lj=l[j]
    d=sum(np.conj(u[x,j])*S[x] for x in range(V)); de=W.conj().T@d@W                         # eigenbasis of H
    w=E[None,:]-E[:,None]; chi=e*e/(e*e+w*w); X=chi*de; Y=1j*w/(e*e+w*w)*de
    mu=.5*(P[:,None]+P[None,:])*abs(de)**2; ch=chi; t2=tw(w,T); kap=v0/2*np.log((v0+1)/(v0-1))
    b=(2*t2*mu).sum()
    I=dict(gain=(2*t2*(1-ch**2)+(2-kap)*ch**2/T), kick1=v0**2/(2*T*T)*w*w*t2*ch**2, kick2=4*kap*T/v0**2*(w/(e*e+w*w))**2, cross=4*kap*t2*ch*(1-ch))
    I={k:(q*mu).sum() for k,q in I.items()}; coef=lj-lj**2*(I['gain']-I['kick1']-I['kick2']-I['cross'])
    ctl=lj-lj**2*(I['gain']-I['kick1']-I['kick2'])                                            # control: cross term forgotten
    m=np.array([bin(i).count('1') for i in range(2**V)]); mE=np.rint(np.real(np.einsum('ki,k,ki->i',W.conj(),m,W))).astype(int)
    assert np.abs(np.real(np.einsum('ki,k,ki->i',W.conj(),m,W))-mE).max()<1e-6 , 'charge mixing'
    out=[]
    for Z0 in zetas:
        lam=np.sqrt(Z0/v0); t=lj*Z0/T; r=(v0-1)/(v0+1); tot=np.zeros(4)
        for q in range(-N,V+N+1):
            st=[(s,nb,nb-(mE[s]-q)) for s in range(2**V) for nb in range(N) if 0<=nb-(mE[s]-q)<N]
            if not st: continue
            sp=np.array([a[0] for a in st]); nb=np.array([a[1] for a in st]); nc=np.array([a[2] for a in st])
            pr=P[sp]*(1-r)**2*r**(nb+nc)
            if pr.sum()<1e-13: continue
            NB=nb[:,None]; NC=nc[:,None]; B=(NB==nb[None,:]-1)*(NC==nc[None,:])*np.sqrt(nb[None,:]*1.); C=(NC==nc[None,:]-1)*(NB==nb[None,:])*np.sqrt(nc[None,:]*1.)
            # pointer matrix elements between states with possibly different spin: elementwise times spin elements
            sb=lambda M:M[np.ix_(sp,sp)]
            z=lam*(B.T+C); zb=z.T; pi=-1j/lam*(C-B.T); pib=pi.conj().T
            G2=lj*(zb*sb(Y)+z*sb(Y.conj().T)); G1=t/2*(pib*sb(X)+pi*sb(X.conj().T))
            coup=zb*sb(de)+z*sb(de.conj().T)
            same=(sp[:,None]==sp[None,:]); diag=(nb[:,None]==nb[None,:])*(nc[:,None]==nc[None,:])
            z2=lam**2*same*(np.diag(nb+nc+1.)+((NB==nb[None,:]-1)*(NC==nc[None,:]-1))*np.sqrt(nb[None,:]*nc[None,:]*1.)+(((NB==nb[None,:]-1)*(NC==nc[None,:]-1))*np.sqrt(nb[None,:]*nc[None,:]*1.)).T)
            p2=same*(2*np.diag(nb+nc+1.)*1.)/lam**2-z2/lam**4
            ea,Ua=np.linalg.eigh(G2); ec,Uc=np.linalg.eigh(G1)
            U=(Ua*np.exp(1j*ea))@Ua.conj().T@((Uc*np.exp(-1j*ec))@Uc.conj().T)
            ex=lambda M:np.real((U.conj()*(M@U)*pr).sum())
            tot+=np.array([ex(np.diag(E[sp]).astype(complex)),ex(-lj*coup),ex(z2.astype(complex)),ex(p2.astype(complex))])
        v=np.sqrt(tot[2]*tot[3]); D=tot[0]-(P*E).sum()+tot[1]+lj*tot[2]+2*T*(s_ent(v)-s_ent(v0)); out.append(D/Z0)
    return lj,b,I,coef,ctl,out,FA
print('TEST 1: literal pointer; (trial free energy - F(A))/<|z|^2> against the second order formula; control = formula without the chi(1-chi) term',flush=True)
for shape,ph,T,j,e,v0 in (((4,),.0,.5,1,.6,2.),((4,),1.9,.4,1,1.,1.8),((4,),2.6,1.3,2,1.5,2.2)):
    V,bonds=lattice(shape); lj,b,I,coef,ctl,out,FA=literal(shape,[ph/4]*len(bonds),T,j,e,v0,(.02,.005))
    print(' ring4 phi=%.1f T=%.1f l=%.3f b=%.4f lb=%.3f | formula %.6f control %.6f | literal'%(ph,T,lj,b,lj*b,coef,ctl),' '.join('%.6f'%o for o in out),'| extrapolated %.6f'%((4*out[1]-out[0])/3),flush=True)
print(' memory MB',round(mem()))

# ---- Test 2: extensivity of the remainder of U2 (all modes at once, fixed field, fixed e) and of U1
print('TEST 2: (exact - second order)/(zeta^2 V), Gaussian fields on all modes with p=1; must not grow with L',flush=True)
def remainder(L,T,e,zeta,ns):
    V,bonds,S,H,l,u,E,W=system((L,),[1.5/L]*L); P,_=gibbs(E,T); w=E[None,:]-E[:,None]; r=np.zeros(2); fil=1j*w/(e*e+w*w); chi=e*e/(e*e+w*w)
    Se=[W.conj().T@s@W for s in S]
    for _ in range(ns):
        g=(rng.normal(size=V)+1j*rng.normal(size=V))*np.sqrt(zeta/2); h=u@(l*g)
        M=sum(np.conj(h[x])*Se[x] for x in range(V)); B=M+M.conj().T; Y=fil*M; G=Y+Y.conj().T; X=chi*M; G1=X+X.conj().T
        for k,(GG,BB) in enumerate(((G,B),(G1,None))):
            for sg in (1,-1):
                ea,Ua=np.linalg.eigh(sg*GG); U=(Ua*np.exp(1j*ea))@Ua.conj().T
                val=(P[None,:]*abs(U)**2*(E[:,None])).sum()-(P*E).sum()
                sec=.5*((P[:,None]-P[None,:])*w*abs(GG)**2).sum()
                if BB is not None:
                    val-=np.real(np.einsum('ki,kl,li,i->',U.conj(),sg*BB,U,P,optimize=True)); sec+=-np.real(1j*(P[:,None]*(BB@GG-GG@BB).T).trace()) if False else np.real(1j*np.einsum('i,ii->',P,GG@BB-BB@GG))
                r[k]+=(val-sec)/2/ns
    return r/(zeta**2*V)
for e in (.6,.05):
    print('  e=%.2f'%e,' '.join('L=%d: U2 %.3f U1 %.4f;'%((L,)+tuple(remainder(L,.5,e,2e-3 if e>.1 else 2e-4,ns))) for L,ns in ((4,60),(6,40),(8,8))),flush=True)
print(' memory MB',round(mem()))

# ---- Test 3: Lemma R as an inequality: X=(1/V) sum (l_j^2 b_j - l_j)^+ against u=[F(A)-F(0)]/V
print('TEST 3: excess X=(1/V)sum_j(l_j^2 b_j-l_j)^+, u, and X/sqrt(u); max l b at A=0',flush=True)
def lemma(shape,A,T,scale=1.,fac=1.,delta=0.):
    V,bonds,S,H,l,u,E,W=system(shape,A,scale,delta); P,FA=gibbs(E,T); Se=np.array([W.conj().T@s@W for s in S]); w=E[None,:]-E[:,None]; t2=tw(w,T)*(P[:,None]+P[None,:])
    b=np.array([(t2*abs(np.tensordot(np.conj(u[:,j]),Se,1))**2).sum() for j in range(V)]); return V,FA,l,b,np.clip(l*l*b-fac*l,0,None).sum()/V
for shape in ((4,),(6,),(8,),(4,2),(2,2,2)):
    V,bonds=lattice(shape); d=len(shape)
    for T in (.25,1.):
        V,F0,l,b,X0=lemma(shape,[0]*len(bonds),T); lb0=(l*b).max(); worst=0; small=[]
        for a in (.02,.05,.1,.2,.4,.8):
            for kind in range(3):
                A=[a if mu==0 else 0 for _,_,mu in bonds] if kind==0 else list(a*rng.uniform(-1,1,len(bonds)))
                V,FA,l,bb,X=lemma(shape,A,T); u=(FA-F0)/V
                if u>1e-9: worst=max(worst,X/np.sqrt(u)); small.append((u,X))
        small.sort(); umin=[x for x in small if x[1]>1e-9]
        print(' ',shape,'T=%.2f max l b(A=0) %.3f X0 %.1e | max X/sqrt(u) %.3f | smallest u with X>0: %s | CONTROLS at A=0: factor 1/2: X=%.3f, hopping times 1/2: X=%.3f'%(T,lb0,X0,worst,'%.4f'%umin[0][0] if umin else 'none',lemma(shape,[0]*len(bonds),T,1.,.5)[4],lemma(shape,[0]*len(bonds),T,.5)[4]),flush=True)
print(' memory MB',round(mem()))

# ---- Test 4: trace inequality for fields that depend on imaginary time (needed for thermal pointers), ascent in h
print('TEST 4: |Tr prod_k exp(-H_A(h^k)/(nT))|/Z(0), n slices, random A and h, hill climbing',flush=True)
from scipy.linalg import expm
def ratio(shape,A,hs,T,c=1.,delta=0.,cache={}):
    V,bonds=lattice(shape); S=ops(V); H=np.zeros((2**V,)*2,complex); Ds=[]
    for (x,y,mu),a in zip(bonds,A): h=np.exp(1j*a)*S[x].T@S[y]; H-=h+h.conj().T; Ds.append(S[x]-np.exp(1j*a)*S[y])
    M=np.eye(2**V,dtype=complex); n=len(hs)
    for hh in hs:
        Q=H+c*(abs(hh)**2).sum()*np.eye(2**V)
        for q,D in zip(hh,Ds): Q=Q-np.conj(q)*D-q*D.conj().T
        M=M@expm(-Q/(n*T))
    return abs(np.trace(M))
for c,name in ((1.,'claim'),(.4,'CONTROL |h|^2 times .4')):
    best=0
    for shape in ((4,),(2,2)):
        V,bonds=lattice(shape); m=len(bonds); Z0=ratio(shape,[0]*m,np.zeros((1,m)),.4)
        for tr in range(3):
            A=rng.uniform(-1,1,m)*(tr>0); hs=.3*(rng.normal(size=(3,m))+1j*rng.normal(size=(3,m)))+(tr%2)*1.2*np.array([(-1)**(x if len(shape)==1 else (x&1)+(x>>1)) for x,_,_ in bonds]); cur=ratio(shape,A,hs,.4,c)/Z0
            for it in range(150):
                A2=A+.15*rng.normal(size=m); h2=hs+.12*(rng.normal(size=hs.shape)+1j*rng.normal(size=hs.shape)); 
                if it%5==0: h2=hs*.8; A2=A*.8
                if it%5==1: h2=hs*1.15
                r=ratio(shape,A2,h2,.4,c)/Z0
                if r>cur: A,hs,cur=A2,h2,r
            best=max(best,cur)
    print('  %s: largest ratio %.6f'%(name,best),flush=True)
# ---- Test 5: the final formula from my own derivation (float, midpoint mesh, singularity T/E subtracted, int 1/E=0.2527310)
n=96; q=np.pi*(np.arange(n)+.5)/n; c1=2-2*np.cos(q); Eq=(c1[:,None,None]+c1[None,:,None]+c1[None,None,:]).ravel()
def cR(T,be):
    res=9
    for ep in np.linspace(.5-T*np.log(2)/3,12**.5/6,21):
        D=np.maximum(3*ep+6*(2/3-ep)*(1-Eq/6),.03); f=np.maximum(1-be*Eq,0)*np.sqrt(D/2/Eq)/np.tanh(np.sqrt(Eq*D/2)/T); res=min(res,.5-3*be*(1-ep)-(f-T/Eq).mean()-T*.2527310)
    return res
print('TEST 5: c_R(T) float:',' '.join('%.2f:%.4f'%(T,max(cR(T,be) for be in (.04,.05,.06,.08,.1,.12))) for T in (.1,.3,.5,1.,1.2,1.45,1.5)))
y=np.linspace(0,np.log(2),200); print('TEST 6: sup over y of sum_i sech^2(y+i ln2) = %.4f (2/ln2=%.4f)'%(max((1/np.cosh(v+np.arange(-60,61)*np.log(2))**2).sum() for v in y),2/np.log(2)))
print('RESULT tests_lemma done, max memory MB',round(mem()))
