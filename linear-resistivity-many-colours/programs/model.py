# The Hamiltonian itself for few colours. Part 1: exact algebra (sums of products of Majorana operators, no matrices), a line of 3 sites, N = 4 colours,
# levels 0, 1, 2, multiplicities (2, 1, 1). Part 2: exact diagonalisation of one level-1 bath, second order in J.
import sys, resource
import numpy as np
bad=0
def test(name,ok,info=''):
    global bad; print(('ok    ' if ok else 'FAIL  ')+name+' '+info); bad+=(not ok)
def control(name,holds,info=''):
    global bad; print('CONTROL '+name+(': ACCEPTED ' if holds else ': refused ')+info); bad+=bool(holds)
class Op(dict):                                    # {increasing tuple of indices: coefficient}; g_k g_l = - g_l g_k, g_k^2 = 1
    def __add__(a,b):
        r=Op(a)
        for k,v in b.items(): r[k]=r.get(k,0)+v
        return r
    def __rmul__(a,s): return Op({k:s*v for k,v in a.items()})
    def __matmul__(a,b):
        r=Op()
        for k,v in a.items():
            for l,u in b.items():
                z=list(k); s=1
                for x in l:                        # multiply by g_x from the right
                    i=len(z)
                    while i and z[i-1]>x: i-=1; s=-s
                    if i and z[i-1]==x: z.pop(i-1)
                    else: z.insert(i,x)
                z=tuple(z); r[z]=r.get(z,0)+s*u*v
        return r
    def size(a): return max([abs(v) for v in a.values()],default=0.)
    def dag(a): return Op({k:np.conj(v)*(-1)**(len(k)*(len(k)-1)//2) for k,v in a.items()})
com=lambda a,b:(a@b)+(-1)*(b@a)
class Space:
    def __init__(s): s.tag=[]
    def new(s,tag): s.tag.append(tag); return Op({(len(s.tag)-1,):1.})
def tower(sp,level,labels,M,J,zero):               # level j couples to an own copy of every level l < j with the weight 1/j
    chi={I:sp.new(I) for I in labels}; H=zero
    if level==0: return chi,H
    n=len(labels)
    for l in range(level):
        up,h=tower(sp,l,[I+((level,l,a),) for I in labels for a in range(M[level])],M,J,zero); H=H+h
        for p in range(n):
            for q in range(p):
                I,K=labels[p],labels[q]
                for a in range(M[level]): H=H+(J/2/n**.5*level**-.5/M[level]**.5*.5j*1j)*(chi[I]@chi[K]@up[I+((level,l,a),)]@up[K+((level,l,a),)])
    return chi,H
t,J,Jc,N,Mc=1.,.9,.7,4,2; sp=Space(); gam={}; Hh=Op(); Hb=Op(); X=(0,1,2)
for x in X:
    for i in range(N): gam[x,i]=sp.new((('c',x),i))
for x in X:
    chi,h=tower(sp,2,[(('b',x),i,a) for i in range(N) for a in range(Mc)],{1:1,2:1},J,Op()); Hb=Hb+h
    for i in range(N):
        for j in range(i):
            for a in range(Mc): Hb=Hb+(Jc/N**.5/Mc**.5*.5j*1j)*(gam[x,i]@gam[x,j]@chi[(('b',x),i,a)]@chi[(('b',x),j,a)])
for x in X[:-1]:
    for i in range(N): Hh=Hh+(.5j*t)*(gam[x,i]@gam[x+1,i])
H=Hh+Hb; test('H is self-adjoint',(H+(-1)*H.dag()).size()<1e-12,'%d Majorana operators, %d terms'%(len(sp.tag),len(H)))
def charge(keep):                                  # rotation in the colour planes (1,2), (3,4)
    d={}
    for k,tag in enumerate(sp.tag):
        if keep(tag): d.setdefault((tag[0],tag[1]//2)+tag[2:],{})[tag[1]%2]=Op({(k,):1.})
    r=Op()
    for v in d.values(): r=r+.5j*(v[0]@v[1])
    return r
Q=[charge(lambda tag:tag[0][1]==x) for x in X]; test('total charge conserved',com(H,Q[0]+Q[1]+Q[2]).size()<1e-12)
v=com(H,charge(lambda tag:tag[0][0]=='c')).size(); control('charge of c alone conserved',v<1e-6,'commutator %.3f'%v)
Jt=1j*com(H,Q[1]+2*Q[2]); Jf=Op()
for x in X[:-1]:
    for j in (0,2): Jf=Jf+(-.5j*t)*((gam[x,j]@gam[x+1,j+1])+(gam[x+1,j]@gam[x,j+1]))
test('i[H, sum x Q_x] = +- the current of c',min((Jt+(-1)*Jf).size(),(Jt+Jf).size())<1e-12)
def flip(op,S): return Op({k:v*(-1)**sum(i in S for i in k) for k,v in op.items()})
S1={k for k,tag in enumerate(sp.tag) if tag[1]==0}; J1=Op()
for x in X[:-1]: J1=J1+(-.5j*t)*((gam[x,0]@gam[x+1,1])+(gam[x+1,0]@gam[x,1]))
test('colour 1 -> -colour 1, with its bath: symmetry, and the current of the pair (1,2) is odd',(flip(H,S1)+(-1)*H).size()<1e-12 and (flip(J1,S1)+J1).size()<1e-12)
control('colour 1 of c -> -, without the bath: symmetry',(flip(H,{k for k in S1 if sp.tag[k][0][0]=='c'})+(-1)*H).size()<1e-6)
I=next(tag for tag in sp.tag if tag[0]==('b',0) and len(tag)==4 and tag[3][:2]==(2,1)); S2={k for k,tag in enumerate(sp.tag) if tag[:4]==I}     # a level-1 fermion inside level 2
inside=Op({k:v for k,v in H.items() if all(sp.tag[i][0]==('b',0) and len(sp.tag[i])>3 and sp.tag[i][3][:2]==(2,1) for i in k)})
test('sign change of one level-1 fermion with its level-0 fermions: symmetry of its bath',len(S2)==2 and len(inside)>0 and (flip(inside,S2)+(-1)*inside).size()<1e-12,'%d terms'%len(inside))
control('the same without the level-0 fermion',(flip(inside,{min(S2)})+(-1)*inside).size()<1e-6)
Sm={k for k,tag in enumerate(sp.tag) if tag[1]%2==1}; test('charge conjugation (even colours -> -): symmetry, current odd',(flip(H,Sm)+(-1)*H).size()<1e-12 and (flip(Jf,Sm)+Jf).size()<1e-12)
# part 2: G(tau) = 1/2 - J^2 ((n-1)/n) tau (beta-tau)/16 + O(J^4) for level 1 with a free top, for every M: tests A_1 = 1/4 and Sigma = J^2 A_1 G
def mats(n):
    k=(n+1)//2; X=np.array([[0,1],[1,0]],complex); Y=np.array([[0,-1j],[1j,0]]); Z=np.diag([1.,-1]).astype(complex); o=[]
    for j in range(k):
        for P in (X,Y):
            m=np.eye(1,dtype=complex)
            for i in range(k): m=np.kron(m,Z if i<j else P if i==j else np.eye(2))
            o.append(m)
    return o
def coeff(n,M): return (coeff1(n,M,.02)+coeff1(n,M,-.02))/2        # the mean removes the odd orders
def coeff1(n,M,J,tau=.4,beta=1.):
    sp=Space(); chi,h=tower(sp,1,[(i,) for i in range(n)],{1:M},J,Op()); g=mats(len(sp.tag)); H=np.zeros_like(g[0])
    for k,v in h.items():
        m=np.eye(len(H),dtype=complex)
        for i in k: m=m@g[i]
        H+=v*m
    e,v=np.linalg.eigh(H); x=v.conj().T@g[0]@v; p=np.exp(-beta*e); q=.5*np.sum(np.exp(-(beta-tau)*e)[:,None]*np.exp(-tau*e)[None,:]*np.abs(x)**2)/np.sum(p)
    return (.5-q)/J**2/(tau*(beta-tau)/16)
w=[(n,M,coeff(n,M)) for n,M in ((2,1),(2,3),(3,2),(4,1),(4,2))]
test('second order in J: factor (n-1)/n for (n,M)',max(abs(c-(n-1)/n) for n,M,c in w)<1e-3,' '.join('(%d,%d) %.5f'%v for v in w))
control('second order in J: factor 1 for n = 4',abs(w[-1][2]-1)<1e-2)
print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
print('RESULT ok' if not bad else 'RESULT FAILED %d'%bad)
