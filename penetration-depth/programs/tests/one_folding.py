# Folding lemma: E_slab(A)-E_slab(0) >= E_torus(mirrored A)-E_torus(0). Torus 4x2 (double bonds in direction 2) with (U,J), slab 2x2 with (U/2,2J), random fields.
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from one_common import *
rng=np.random.default_rng(5); print("START",time.ctime())
def energies(ns,bonds,U,J,cut,As):
    out=np.full(len(As),np.inf)
    for Q in (0,1,-1):
        c=basis(ns,cut,Q); D=sp.diags(U/2*charge2(c,cut,ns)); hs=[hop(c,cut,x,y) for x,y in bonds]
        for i,A in enumerate(As):
            H=D.astype(complex)
            for h,a,(jb) in zip(hs,A,J): H=H-(jb/2)*(np.exp(-1j*a)*h+np.exp(1j*a)*h.T)
            out[i]=min(out[i],e0(H.tocsr()))
        mem()
    return out
s=lambda i,k:2*(i%4)+k
worst=9;viol=0
for U,cut in ((2.,2),(4.,2),(8.,2)):
    J=1.; nA=5
    # slab bonds: (i,0)-(i,1) twice for i=0,1 ; (0,k)-(1,k)
    a=rng.uniform(-np.pi,np.pi,(nA,6)); a[0]*=0; a[1]*=.1
    sb=[(0,1),(1,0),(2,3),(3,2),(0,2),(1,3)]
    Es=energies(4,sb,U/2,[2*J]*6,5,a)
    # torus rows 0,1 = slab rows 0,1; rows 2,3 = mirror of 1,0; crossing bonds 1-2, 3-0 with A=0
    tb=[];tA=[]
    for i,r in ((0,0),(1,1),(2,1),(3,0)):
        tb+=[(s(i,0),s(i,1)),(s(i,1),s(i,0))]; tA+=[2*r,2*r+1]
    tb+=[(s(0,0),s(1,0)),(s(0,1),s(1,1)),(s(3,0),s(2,0)),(s(3,1),s(2,1))]; tA+=[4,5,4,5]
    aa=np.c_[a[:,tA],np.zeros((nA,4))]; tb+=[(s(1,0),s(2,0)),(s(1,1),s(2,1)),(s(3,0),s(0,0)),(s(3,1),s(0,1))]
    Et=energies(8,tb,U,[J]*len(tb),cut,aa)
    ds,dt=Es[1:]-Es[0],Et[1:]-Et[0]
    if U==2.: Ew=energies(8,tb,U,[2*J]*len(tb),cut,aa); ctrl=(ds/(Ew[1:]-Ew[0])).min()   # control: J on the torus not halved
    print("U/J torus",U,"slab U/J",U/4,"dE slab",np.round(ds,5),"dE torus",np.round(dt,5),"ratio",np.round(dt/ds,4)); viol+=int((ds<dt-1e-7).sum()); worst=min(worst,(ds/dt).min())
print("CONTROL J not halved, slab U/J 0.5: ratio",round(ctrl,4),"(must be below 1)")
print("RESULT fold violations",viol,"smallest slab/torus",round(worst,4),"mem MB",round(mem()),time.ctime())
