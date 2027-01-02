# Lemma 1: F(A,xi,V) >= mean over x of F_u(v_x), couplings that differ from bond to bond and from component to component.
# Rings of two (double bond) and four units, torus 2 x 2 (double bonds). L = 2 is allowed: a pair of planes cuts both bonds.
from five import *
rng=np.random.default_rng(11)
def rnd(free45=False):
    V=rng.uniform(0,1.5,5); V[3]+=.05
    if not free45: V[4]=V[3]
    return tuple(V)
def ring(N,Vs,As,xs): return [(j,(j+1)%N,Vs[j],As[j],xs[j]) for j in range(N)]
def mean_ring(S,N,Vs,T): return np.mean([S.F(ring(N,[(Vs[x] if j%2==0 else Vs[x-1]) for j in range(N)],[0]*N,[0]*N),T) for x in range(N)])
def run(name,S,N,T,cases,src=True,free45=False):
    low=9
    for c in range(cases):
        Vs=[rnd(free45) for _ in range(N)]; As=np.zeros(N) if free45 else rng.uniform(-np.pi,np.pi,N); xs=(rng.normal(size=N)+1j*rng.normal(size=N))*.4*(c%2) if src and not free45 else [0]*N
        low=min(low,S.F(ring(N,Vs,As,xs),T)-mean_ring(S,N,Vs,T))
    check(name+", %d cases"%cases,low>-1e-9,"smallest difference %.4f"%low)
for T in (.1,.5):
    for W in (0,.3):
        n,w2,_=unit16(False); run("version F, 2 units, 256 states, T=%.1f W=%.1f"%(T,W),Sys(n,2,W*w2),2,T,12)
        run("version E, 4 units, all patterns, T=%.1f W=%.1f"%(T,W),Sys(unit7(),4,dead(T,W)),4,T,6)
T=.3; a=Sys(unit16(True)[0],2,.2*w2); b=Sys(unit7(),2,dead(T,.2)); Vs=[rnd(),rnd()]; bo=ring(2,Vs,[.7,-1.1],[.3,.2j])
check("version E: 16 states with P and the basis s,1,2,3,+,-,dead agree",abs(a.F(bo,T)-b.F(bo,T))<1e-9)
run("(ii): five different couplings, no phase",Sys(unit7(),4,dead(.2)),4,.2,8,free45=True)
n,w2,_=unit16(False); SF=Sys(n,4); run("version F, 4 units, 65536 states, T=0",SF,4,0,2,src=False); del SF
# torus 2 x 2: sites 0..3 = (i,j); each pair of neighbours has two bonds
S=Sys(unit7(),4,dead(.2)); low=9
def torus(f):
    B=[]
    for i in range(2):
        for j in range(2): B+=[(2*i+j,2*((i+1)%2)+j)+f((i,j),0),(2*i+j,2*i+(j+1)%2)+f((i,j),1)]
    return B
for c in range(5):
    V={((i,j),k):rnd() for i in range(2) for j in range(2) for k in range(2)}; PH={q:rng.uniform(-3,3) for q in V}
    lhs=S.F(torus(lambda x,k:(V[x,k],PH[x,k],0)),.2); m=[]
    for i in range(2):
        for j in range(2):
            pl={0:V[(i,j),0],1:V[(i,j),1]}; mi={0:V[((i-1)%2,j),0],1:V[(i,(j-1)%2),1]}
            m.append(S.F(torus(lambda x,k:(pl[k] if x[k]==0 else mi[k],0,0)),.2))
    low=min(low,lhs-np.mean(m))
check("torus 2 x 2 with random phases and couplings, T=.2, 5 cases",low>-1e-9,"smallest difference %.4f"%low)
# cases that must fail
S=Sys(unit7(),4,dead(.05)); X,Y=(0,0,0,1,0),(0,0,0,0,1); v=S.F(ring(4,[X,Y,X,Y],[0,np.pi/2,0,np.pi/2],[0]*4),.05)-mean_ring(S,4,[X,Y,X,Y],.05)
check("V_4 and V_5 different together with a phase: the inequality is false",v<-.05,"%.4f"%v,control=True)
S=Sys(unit7(),3,dead(.05)); U=(0,0,0,-1,-1); v=S.F(ring(3,[U]*3,[np.pi]*3,[0]*3),.05)-S.F(ring(3,[U]*3,[0]*3,[0]*3),.05)
check("negative coupling on a ring of three (no mirror): a flux lowers the energy",v<-.05,"%.4f"%v,control=True)
finish()
