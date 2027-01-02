"""Third test, written from the text of the theorems only, in floating point (no proof): parity and gap of the vortex-free classes, Chern numbers,
the wall inequality (attack with periodic and open cells), the arithmetic of the theorems, pairs of bonds whose reversal needs no flux,
and the amplitude of pairs that contain unpaired electrons."""
import numpy as np, itertools, math, resource, sys
rng=np.random.default_rng(5)
def peak(): return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20
def hmat(n,bonds,chi,x,s,tri=(1,1,1)):           # H=(1/4) sum h a a ; bonds (v,w,k), s per bond (0 = absent)
    A=np.zeros((6*n,6*n))
    def put(i,j,c): A[i,j]+=2*c; A[j,i]-=2*c
    for v in range(n):
        for o in (0,3):
            for (p,q),g in zip(((0,1),(1,2),(2,0)),tri): put(6*v+o+p,6*v+o+q,chi[v]*g)
        put(6*v+2,6*v+5,x)
    for (v,w,k),e in zip(bonds,s):
        if e and chi[v]==chi[w]: put(6*v+k,6*w+k+3,x*e)
    return 1j*A
def torus(L): return [((a*L+b),(((a+1)%L)*L+b),0) for a in range(L) for b in range(L)]+[((a*L+b),(a*L+(b+1)%L),1) for a in range(L) for b in range(L)]
def sheet(L,M): return [(a*M+b,(a+1)*M+b,0) for a in range(L-1) for b in range(M)]+[(a*M+b,a*M+b+1,1) for a in range(L) for b in range(M-1)]
def lnZ(h,b):
    e=np.linalg.eigvalsh(h); e=e[len(e)//2:]; return np.sum(np.logaddexp(b*e/2,-b*e/2))
def E0(h): e=np.linalg.eigvalsh(h); return -e[len(e)//2:].sum()/2
def pf(A):                                        # Pfaffian by elimination with pivots
    A=A.copy(); n=len(A); r=1.
    for i in range(0,n,2):
        j=i+1+np.argmax(abs(A[i,i+1:]))
        if j!=i+1: A[[i+1,j]]=A[[j,i+1]]; A[:,[i+1,j]]=A[:,[j,i+1]]; r=-r
        p=A[i,i+1]; r*=np.sign(p)
        if p==0: return 0
        t=A[i,i+2:]/p; u=A[i+1,i+2:]; A[i+2:,i+2:]+=np.outer(u,t)-np.outer(t,u)
    return r
def outer_value(h,n,bonds,s):                     # value of prod_b (i s_b a_up a_down) in the vacuum
    A=(h/1j).real; N=6*n; o=[]
    sg=1
    for (v,w,k),e in zip(bonds,s): o+=[6*v+k,6*w+k+3]; sg*=e
    for v in range(n): o+=[6*v+2,6*v+5]
    P=np.array(o); inv=sum(1 for i in range(N) for j in range(i) if P[j]>P[i])
    # prod i a a (ordered as o) = i^{N/2} a_o1 a_o2 ... ; vacuum: (-1)^{N/2} sgn Pf of A in this order
    return sg*(-1)**(N//2)*pf(A)*(-1)**inv
bad=0
def say(name,ok,txt=''):
    global bad; bad|=(not ok); print(('ok   ' if ok else 'WRONG')+' '+name+' '+txt,flush=True)
def cst(x,b=np.inf):
    k=4/math.sqrt(3+x*x)-.56/b; B=2*(4+x); e=k/(2*x+4); return .5*(math.sqrt(B*B+x*x*e*e)-B) if k>0 else None
# 1 parity of the vacuum, gap
for L in (4,6):
    bd=torus(L); n=L*L
    for x in (.5,1.,1.6,2.2):
        for c in (1,-1):
            vals=[];g=9
            for h1,h2 in itertools.product((0,1),(0,1)):
                s=[(-1 if (k==0 and h1 and v//L==0) or (k==1 and h2 and v%L==0) else 1) for v,w,k in bd]
                H=hmat(n,bd,[c]*n,x,s); vals.append(int(outer_value(H,n,bd,s))); g=min(g,abs(np.linalg.eigvalsh(H)).min())
            want=[-1,1,1,1] if x<3**.5 else [1,1,1,1]
            if L==4 or c==1: say(f'parity L={L} x={x} sense {c}',vals==want,f'{vals} smallest excitation {g:.3f}')
# 2 Chern numbers, minimum of the band, pair amplitude of the unpaired electrons
def hk(k1,k2,c,x,tri=(1,1,1)):
    A=np.zeros((6,6),complex)
    def put(i,j,z): A[i,j]+=2*z; A[j,i]-=2*np.conj(z)
    for o in (0,3):
        for (p,q),g in zip(((0,1),(1,2),(2,0)),tri): put(o+p,o+q,c*g)
    put(2,5,x); put(0,3,x*np.exp(1j*k1)); put(1,4,x*np.exp(1j*k2)); return 1j*A
def chern(c,x,N=18,tri=(1,1,1)):
    U=[[np.linalg.eigh(hk(2*np.pi*(i+.5)/N,2*np.pi*(j+.5)/N,c,x,tri))[1][:,:3] for j in range(N)] for i in range(N)]
    F=0
    for i in range(N):
        for j in range(N):
            a,b,cc,d=U[i][j],U[(i+1)%N][j],U[(i+1)%N][(j+1)%N],U[i][(j+1)%N]
            F+=np.angle(np.linalg.det(a.conj().T@b)*np.linalg.det(b.conj().T@cc)*np.linalg.det(cc.conj().T@d)*np.linalg.det(d.conj().T@a))
    return F/2/np.pi
for x in (.5,1.,1.6,2.2):
    c1,c2=chern(1,x),chern(-1,x); say(f'Chern x={x}',abs(c1+c2)<1e-9 and abs(abs(c1)-(x<3**.5))<1e-9,f'{c1:+.6f} {c2:+.6f}')
def pairamp(c,x,L=40):
    G={}
    M=[np.zeros((6,6),complex) for _ in range(2)]
    for i in range(L):
        for j in range(L):
            k1,k2=2*np.pi*(i+.5)/L,2*np.pi*(j+.5)/L
            w,v=np.linalg.eigh(hk(k1,k2,c,x)); g=2*v[:,3:]@v[:,3:].conj().T   # <a_j(R) a_k(R')> , sign of the filled half fixed below
            for d,ph in enumerate((np.exp(1j*k1),np.exp(1j*k2))): M[d]+=g*np.conj(ph)/L**2
    f=np.zeros((3,6),complex)
    for k in range(3): f[k,k]=.5; f[k,k+3]=.5j
    return [f@m@f.T for m in M]
x=1.
P,Q=pairamp(1,x),pairamp(-1,x)
print('pair amplitudes <f_k(v) f_k2(v+e1)> and the same for e2, sense +: modulus, phase of the ratio e2/e1 in degrees; sense -')
mx=0
for k in range(3):
    for q in range(3):
        a,b=P[0][k,q],P[1][k,q]; a2,b2=Q[0][k,q],Q[1][k,q]
        if min(abs(a),abs(b))>.01:
            ph=np.degrees(np.angle(b/a)); mx=max(mx,min(abs(ph),180-abs(ph))); print(f'   k={k+1},{q+1}: {abs(a):.4f} {abs(b):.4f} phase {ph:+8.2f}   sense -: {abs(a2):.4f} {abs(b2):.4f} phase {np.degrees(np.angle(b2/a2)):+8.2f}')
print('   largest distance of a relative phase from 0 or 180 degrees:',round(mx,2),' conjugation error',max(abs(P[d]-Q[d].conj()).max() for d in (0,1)))
def realspace(c,x,L=6):                            # the same amplitudes from the matrix of the whole torus; periodic class
    bd=torus(L); w,v=np.linalg.eigh(hmat(L*L,bd,[c]*L*L,x,[1]*len(bd))); g=2*v[:,w>0]@v[:,w>0].conj().T
    f=lambda u,k: [(6*u+k,.5),(6*u+k+3,.5j)]
    am=lambda u,k,z,q: sum(a*b*g[i,j] for i,a in f(u,k) for j,b in f(z,q))
    return am(0,0,L,0),am(0,0,1,0),am(0,0,L,1),am(0,0,1,1)
def kspace(c,x,L=6):
    M=[np.zeros((6,6),complex) for _ in range(2)]
    for i in range(L):
        for j in range(L):
            k1,k2=2*np.pi*i/L,2*np.pi*j/L; w,v=np.linalg.eigh(hk(k1,k2,c,x)); g=2*v[:,3:]@v[:,3:].conj().T
            for d,ph in enumerate((np.exp(1j*k1),np.exp(1j*k2))): M[d]+=g*np.conj(ph)/L**2
    f=np.zeros((3,6),complex)
    for k in range(3): f[k,k]=.5; f[k,k+3]=.5j
    A,B=[f@m@f.T for m in M]; return A[0,0],B[0,0],A[0,1],B[0,1]
r,k=realspace(1,1.),kspace(1,1.); m=realspace(-1,1.)
say('pair amplitude: two ways agree, opposite sense = complex conjugate',max(abs(a-b) for a,b in zip(r,k))<1e-10 and max(abs(a-b.conjugate()) for a,b in zip(r,m))<1e-10,f'phase e2/e1 on 6x6 cells {np.degrees(np.angle(r[1]/r[0])):+.2f} and {np.degrees(np.angle(r[3]/r[2])):+.2f} degrees')
say('pair amplitude is not real up to one phase',mx>60)
# 3 the wall inequality: own attack (coordinate descent from random starts)
def ratio(n,bd,chi,Om,s,x,b):
    c2=[-c if Om[v] else c for v,c in enumerate(chi)]
    G=sum(1 for (v,w,k),e in zip(bd,s) if e and Om[v]!=Om[w])
    if G==0: return None
    return (lnZ(hmat(n,bd,c2,x,s),b)-lnZ(hmat(n,bd,chi,x,s),b))/(b*G),G
worst={}
for name,n,bd in (('torus 3x3',9,torus(3)),('sheet 2x4',8,sheet(2,4))):
  for x,b in ((1.,5.),(1.,943.),(1.7,20.),(.3,40.),(1.,1.5)):
    best=9
    for st in range(6 if (n==9 and x==1. and b>900) else 3):
        Om=rng.integers(0,2,n); Om[0]=1; Om[-1]=0; base=rng.choice((1,-1),n); s=list(rng.choice((1,-1,0),len(bd),p=(.45,.45,.1)))
        def val():
            # condition of the lemma: live bonds between Om and its complement join unequal senses
            for (v,w,k),e in zip(bd,s):
                if e and Om[v]!=Om[w] and base[v]==base[w]: return 9
            r=ratio(n,bd,list(base),Om,s,x,b); return 9 if r is None else r[0]
        base=np.where(Om==1,-1,1); cur=val()
        for it in range(160):
            o=(Om.copy(),base.copy(),list(s)); u=rng.integers(0,3)
            if u==0: s[rng.integers(len(bd))]=int(rng.choice((1,-1,0)))
            elif u==1: v=rng.integers(n); Om[v]^=1; base[v]*=-1
            else: v=rng.integers(n); base[v]*=-1
            new=val()
            if new<=cur: cur=new
            else: Om,base,s=o
        best=min(best,cur)
    c=cst(x,b); worst[(name,x,b)]=(best,c)
    say(f'wall {name} x={x} b={b}',best>=c and best<=x+1e-9,f'smallest gain per bond {best:.4f}, lemma {c:.5f}')
say('control: constant .30 in place of c_* must be violated at x=1',min(v[0] for k,v in worst.items() if k[1]==1.)<.30)
# 4 arithmetic of the theorems
b=1/.00106; say('c_*(1,w/T) w/T >= 2.6 at T=.00106 w',cst(1.,b)*b>=2.6,f'{cst(1.,b)*b:.4f}')
say('largest c_* below .0033',max(cst(y) for y in np.linspace(.01,40,8000))<.0033,f'{max(cst(y) for y in np.linspace(.01,40,8000)):.5f}')
q=math.exp(-2.6)*1.0012**8; S=sum(m*3.**(m-1)*q**m for m in range(4,60,2)); say('loops',q<.075 and S<.004,f'q={q:.5f} sum={S:.5f}')
for m in range(1,9):
    d=m+1; Sm=np.diag([math.sqrt(j*(m+1-j)) for j in range(1,d)],1); nrm=np.linalg.eigvalsh(np.kron(Sm.T,Sm)+np.kron(Sm,Sm.T)).max(); km=2*2**.5 if m==2 else .5*(m+1)**2
    if m>1 and nrm>km+1e-12: say(f'k_{m}',False,f'{nrm} {km}')
say('k_m bounds the hop, m=2..8',True); eta=math.exp(1/33.4)-1; say('hot',6*math.e*eta<=.4958,f'{6*math.e*eta:.5f}'); print('   ratio w/t:',33.4*2*2**.5/.00106, 94.5/.00106)
# 5 two bonds whose reversal is trivial: {l,l'} is a cut of the live graph
def twocuts(n,bd):
    r=[]
    for i,j in itertools.combinations(range(len(bd)),2):
        ad=[[] for _ in range(n)]
        for q,(v,w,k) in enumerate(bd): ad[v].append((w,q in (i,j))); ad[w].append((v,q in (i,j)))
        col=[None]*n; ok=True
        for z in range(n):
            if col[z] is None:
                col[z]=0; st=[z]
                while st:
                    a=st.pop()
                    for c,f in ad[a]:
                        if col[c] is None: col[c]=col[a]^f; st.append(c)
                        elif col[c]!=col[a]^f: ok=False
        if ok: r.append((bd[i][:2],bd[j][:2]))
    return r
T=torus(4); print('   pairs of bonds that flip together for free: torus 4x4',len(twocuts(16,T)),'| one bond missing',len(twocuts(16,T[1:])),'| two bonds at one cell missing',len(twocuts(16,[b for b in T if b not in ((0,4,0),(0,1,1))])),'| one bad cell',len(twocuts(16,[b for b in T if 5 not in b[:2]])),'| open sheet 4x4',len(twocuts(16,sheet(4,4))))
say('two bonds flip together without flux: never on the torus, also with one bond or one cell missing; only corner pairs on an open sheet',
    [len(twocuts(16,T)),len(twocuts(16,T[1:])),len(twocuts(16,[b for b in T if 5 not in b[:2]])),len(twocuts(16,sheet(4,4))),len(twocuts(9,sheet(3,3)))]==[0,0,0,4,4])
print('peak MB',round(peak(),0)); print('SOMETHING WRONG' if bad else 'ALL OK'); sys.exit(int(bad))
