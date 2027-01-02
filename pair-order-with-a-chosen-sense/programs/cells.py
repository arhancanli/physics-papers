"""One cell and two cells of the model with true electrons (floating point; no part of a proof).
Cell with m = 1 site orbital a, the bond orbitals b1, b2 of two bonds, and 12 frame orbitals. All good states are written as spin vectors of their 12 to 15 electrons.
Two cells v, w are joined by TWO bonds (direction 1 and direction 2). The electrons of different cells anticommute: this is kept by the sign (-1)^(number of electrons in v).
Checks: time reversal, spins, rotations, the exact map (all levels), Peierls phases, currents, the antisymmetric part of the response. Controls must fail."""
import numpy as np, itertools, sys, resource
ok=True
def need(name,cond,val=''):
    global ok; ok&=bool(cond); print(('ok    ' if cond else 'WRONG ')+name,val)
u=np.array([1.,0]); d=np.array([0.,1]); r2=2**-.5
def kr(*v):
    o=np.ones(1,complex)
    for a in v: o=np.kron(o,a)
    return o
sing=(kr(u,d)-kr(d,u))*r2; trip=1j*(kr(u,d)+kr(d,u))*r2; ghz=(kr(u,u,u)+kr(d,d,d))*r2
S=[np.array([[0,1],[1,0]])/2,np.array([[0,-1j],[1j,0]])/2,np.diag([.5,-.5])]
def on(op,i,psi):
    n=int(np.log2(len(psi))); p=np.moveaxis(psi.reshape((2,)*n),i,0); return np.moveaxis(np.tensordot(op,p,1),0,i).reshape(-1)
def every(op,psi):
    for i in range(int(np.log2(len(psi)))): psi=on(op,i,psi)
    return psi
TR=np.array([[0,-1],[1,0]])            # u -> d, d -> -u, after complex conjugation
def T(psi): return every(TR,psi.conj())
def triple(psi):                       # (4/sqrt3) S1.(S2 x S3) on the first three spins
    o=0
    for (a,b,c),s in {(0,1,2):1,(1,2,0):1,(2,0,1):1,(0,2,1):-1,(2,1,0):-1,(1,0,2):-1}.items(): o=o+s*on(S[a],0,on(S[b],1,on(S[c],2,psi)))
    return 4/3**.5*o
s1=np.kron(sing,sing); s2=np.transpose(s1.reshape(2,2,2,2),(0,2,1,3)).reshape(-1); s2=s2-np.vdot(s1,s2)*s1; s2/=np.linalg.norm(s2)
M=np.array([[np.vdot(a,triple(b)) for b in (s1,s2)] for a in (s1,s2)]); e,U=np.linalg.eigh(M); cp=U[0,1]*s1+U[1,1]*s2
need('sense: values of (4/sqrt3) S1.(S2xS3) on singlets of four spins are +-1',abs(e-[-1,1]).max()<1e-12)
As=list(itertools.product((0,1),repeat=3)); Fs=list(itertools.product((0,1),repeat=3)); st=[]; vec=[]; sites=[]
for A in As:
    n=sum(A)
    for F in Fs:
        if (sum(F)-n)%2: continue
        head=kr(*([sing]*(n//2)),sing) if n%2==0 else kr(ghz,*([sing]*(n//2)))
        p=kr(head,*[trip if f else sing for f in F],cp)
        for c in (1,-1): st.append((A,F,c)); vec.append(p if c==1 else T(p))
N=len(st); ix={s:i for i,s in enumerate(st)}; bad=0; dip=0; tt=0; ch=0
for A in As:
    I=[i for i in range(N) if st[i][0]==A]; W=np.array([vec[i] for i in I]); bad=max(bad,abs(W.conj()@W.T-np.eye(len(I))).max()); n=sum(A)
    for i in I:
        if st[i][2]==-1: tt=max(tt,abs(T(vec[i])-(-1)**n*vec[ix[(A,st[i][1],1)]]).max())
        q=vec[i].reshape(-1,16).T.reshape(-1); ch=max(ch,abs(triple(q)-st[i][2]*q).max())
    for o in range(12+n):
        for a in range(3): dip=max(dip,abs(W.conj()@np.array([on(S[a],o,w) for w in W]).T).max())
need('good states orthonormal',bad<1e-12,f'{N} states'); need('T|A,F,-> = (-1)^|A| |A,F,+>',tt<1e-12); need('sense of every good state is chi',ch<1e-12)
need('no spin component of any orbital has a matrix element between good states',dip<1e-12,f'{dip:.1e}')
ud=kr(u,sing); need('CONTROL: an unpaired spin that points up has a moment',abs(np.vdot(ud,on(S[2],0,ud)))>.4)
def rot(axis,th):                      # matrix of a spin rotation between good states, and how far it leaves the good space
    R=np.cos(th/2)*np.eye(2)-2j*np.sin(th/2)*sum(a*s for a,s in zip(axis,S)); G=np.zeros((N,N),complex)
    for A in As:
        I=[i for i in range(N) if st[i][0]==A]; W=np.array([vec[i] for i in I]); G[np.ix_(I,I)]=W.conj()@np.array([every(R,w) for w in W]).T
    return G,abs(G.conj().T@G-np.eye(N)).max()
# ---- operators of a cell
f=np.zeros((3,8,8))
for k in range(3):
    for F in Fs:
        if F[k]: G=list(F); G[k]=0; f[k][Fs.index(tuple(G)),Fs.index(F)]=(-1)**sum(F[:k])
gam=[f[k]+f[k].T for k in range(3)]+[-1j*(f[k]-f[k].T) for k in range(3)]; eps=[1,1,1,-1,-1,-1]
def op(fun):
    O=np.zeros((N,N),complex)
    for j,s in enumerate(st):
        for s_,z in fun(*s): O[ix[s_],j]+=z
    return O
fl=lambda A,*b: tuple(a^(i in b) for i,a in enumerate(A))
alpha=lambda b,g: op(lambda A,F,c:[((fl(A,b),F_,c),g[Fs.index(F_),Fs.index(F)]) for F_ in Fs if g[Fs.index(F_),Fs.index(F)]!=0])
Gam=lambda j,k: op(lambda A,F,c:[((A,F_,c),(1j*gam[j]@gam[k])[Fs.index(F_),Fs.index(F)]) for F_ in Fs if (gam[j]@gam[k])[Fs.index(F_),Fs.index(F)]!=0])
X=np.diag([float(s[2]) for s in st]); par=np.diag([(-1.)**sum(s[0]) for s in st]); one=np.eye(N)
C=Gam(0,1)+Gam(1,2)+Gam(2,0)+Gam(3,4)+Gam(4,5)+Gam(5,3); G36=Gam(2,5)
UT=op(lambda A,F,c:[((A,F,-c),1 if c==1 else (-1)**sum(A))])      # T = UT K on the good space of a cell
w_=max(abs(UT@alpha(b,gam[j]).conj()@UT.T.conj()+eps[j]*X@alpha(b,gam[j])).max() for b in (1,2) for j in range(6))
need('T alpha_j T^-1 = - eps_j X alpha_j, eps = + for corners 1,2,3 and - for 4,5,6',w_<1e-12)
# ---- two cells, bonds 1 and 2, both occupied by one electron; nh = number of holes in the two site orbitals (conserved)
kr2=np.kron; P8=np.diag([(-1.)**sum(F) for F in Fs]); av=[kr2(g,np.eye(8)) for g in gam]; aw=[kr2(P8,g) for g in gam]; PP=kr2(P8,P8).diagonal()
up=lambda b: op(lambda A,F,c:[((fl(A,0,b),F,c),1)] if not A[0] else []); dn=lambda b: op(lambda A,F,c:[((fl(A,0,b),F,c),1)] if A[0] else [])
al={(b,j):alpha(b,gam[j]) for b in (1,2) for j in (b-1,b+2)}; rots=[(nm,rot(ax,th),inv) for nm,ax,th,inv in (('turn by 2pi/3 about z',(0,0,1),2*np.pi/3,1),('CONTROL turn by pi about x',(1,0,0),np.pi,0),('CONTROL turn by pi/2 about z',(0,0,1),np.pi/2,0))]
t,x,w=.7,1.,1.3
def Hf(s,c):
    o=0
    for a,z in ((av,c[0]),(aw,c[1])): o=o+z*1j*(a[0]@a[1]+a[1]@a[2]+a[2]@a[0]+a[3]@a[4]+a[4]@a[5]+a[5]@a[3])+x*1j*a[2]@a[5]
    return o+x*1j*(s[0]*av[0]@aw[3]+s[1]*av[1]@aw[4]) if c[0]==c[1] else o
for nh in (0,1,2):
    print(f'-- two cells, {nh} holes')
    kp=[(i,j) for i in range(N) for j in range(N) if all(st[i][0][b]+st[j][0][b]==1 for b in (1,2)) and st[i][0][0]+st[j][0][0]==2-nh]; D=len(kp)
    kv=np.array([a for a,_ in kp]); kw=np.array([b for _,b in kp]); two=lambda O,Q: O[np.ix_(kv,kv)]*Q[np.ix_(kw,kw)]
    xv,xw=X.diagonal()[kv],X.diagonal()[kw]; same=(1+xv*xw)/2; I=np.eye(D); hop=[two(up(b),dn(b)).real for b in (1,2)]; nb=[np.array([float(st[i][0][b]) for i in kv]) for b in (1,2)]
    DD=[1j*two(al[b,b-1]@par,al[b,b+2]) for b in (1,2)]; cell=two(X@C,one)+two(one,X@C); mid=two(G36,one)+two(one,G36)
    def ham(A=(0,0),phys=False,same=same,sense=cell):
        H=w*(sense+x*mid).astype(complex)
        for k in (0,1):
            q=nb[k]; ph=np.exp(1j*A[k]*(q[:,None]-q[None,:])) if phys else 1     # phase of the bond electron
            H-=t*(np.exp(1j*A[k])*hop[k]*ph+np.exp(-1j*A[k])*hop[k].T*ph); H+=w*x*same[:,None]*DD[k]*ph
        return H
    H=ham(); TT=two(UT,UT); Trev=lambda H: abs(TT@H.conj()@TT.T.conj()-H).max()
    need('H hermitian and even under time reversal',abs(H-H.conj().T).max()<1e-12 and Trev(H)<1e-12,f'{D} states')
    need('CONTROL: hops of equal size between unequal senses break the evenness',Trev(ham(same=np.ones(D)))>.1)
    need('CONTROL: senses fixed by hand, + on one cell and - on the other, break the evenness',Trev(ham(sense=two(C,one)-two(one,C)))>.1)
    need('between unequal senses i(X_v-X_w)/2 alpha alpha is even too (not used in the model)',Trev(ham(same=same+(xv-xw)/2))<1e-12)
    need('CONTROL: without the exchange sign of electrons the hop is not hermitian',abs((lambda Q:Q-Q.conj().T)(1j*two(al[1,0],al[1,3]))).max()>.1)
    A=(.37,-1.1); g=np.exp(1j*sum(a*n for a,n in zip(A,nb))); need('Peierls phases: only the hop of a hole keeps a phase',abs(g.conj()[:,None]*ham(A,True)*g[None,:]-ham(A)).max()<1e-12)
    for nm,(Rm,lv),inv in rots:
        if nh==1 and 'pi about x' in nm: continue      # two cells with one hole are too small for this control
        R2=two(Rm,Rm); y=max(lv,abs(R2@H-H@R2).max()); need(f'spin: {nm}: symmetry {bool(inv)}',(y<1e-10)==bool(inv),f'{y:.1e}')
    worst=0; cnt=0
    for c in itertools.product((1,-1),repeat=2):
        J=np.where((xv==c[0])&(xw==c[1]))[0]; a=np.linalg.eigvalsh(H[np.ix_(J,J)]); b=[]
        for s in ((1,1),(1,-1)):
            q=np.where(PP==(-1)**nh)[0]; ef=np.linalg.eigvalsh(Hf(s,c)[np.ix_(q,q)]); b+=[y+w*z for y in ([0.] if nh!=1 else [-t*sum(s),t*sum(s)]) for z in ef]
        b=np.sort(b); cnt+=len(a); worst=max(worst,abs(a-b).max() if len(a)==len(b) else 9)
    need('exact map: every level = level of the holes + level of the free fermions, N_f = N_e mod 2',worst<1e-10,f'{cnt} levels, largest difference {worst:.1e}')
    J=np.where((xv==1)&(xw==1))[0]; HJ=H[np.ix_(J,J)]; E,V=np.linalg.eigh(HJ); g=V[:,0]; HJ=HJ-E[0]*np.eye(len(J)); pw=lambda y,k: y if k==0 else HJ@pw(y,k-1)
    cur=[(-t*1j*(h-h.T))[np.ix_(J,J)]@g for h in hop]; pos=[(n[J]-.5)*g for n in nb]; im=lambda a,b: max(abs(np.vdot(a,pw(b,k)).imag) for k in range(1,6))
    need('lowest state of one sense: unique; mean currents 0',E[1]-E[0]>1e-6 and max(abs(np.vdot(g,c)) for c in cur)<1e-12,f'gap {E[1]-E[0]:.3f}')
    need('hole currents: antisymmetric part of the response 0; with the position of a bond electron: 0',im(*cur)<1e-11 and max(abs(np.vdot(a,pw(b,k))) for a in cur for b in pos for k in range(5))<1e-11)
    print(f'      two bonds that lie in the same faces: antisymmetric part of the response of the bond electrons {im(*pos):.4f}'); big=max(im(*pos),globals().get('big',0))
need('CONTROL: for two such bonds (corner of an open sheet, next to missing bonds) it is NOT 0 in general',big>1e-3,f'{big:.4f}')
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6); print('ALL OK' if ok else 'SOMETHING WRONG'); sys.exit(not ok)
