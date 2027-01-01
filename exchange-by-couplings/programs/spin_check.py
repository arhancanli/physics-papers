# The doubled spin model on the 2 x 2 torus: all 16 orientation patterns, full spin space against free fermions with the parity rule, at rest and in the middle of a hop.
import numpy as np, itertools
from common import *
import common
sx=np.array([[0,1],[1,0]],complex); sy=np.array([[0,-1j],[1j,0]]); sz=np.diag([1.,-1]).astype(complex); I2=np.eye(2)
G={1:np.kron(sx,sx),2:np.kron(sx,sy),3:np.kron(sx,sz),4:np.kron(sy,I2),5:np.kron(sz,I2)}
Ar=S2*(G[1]-1j*G[1]@G[5]); Al=S2*(G[2]+1j*G[2]@G[5]); Au=G[3]; Ad=1j*G[4]@G[5]; I4=np.eye(4)
check('five anticommuting matrices',all(np.allclose(G[a]@G[b]+G[b]@G[a],2*(a==b)*I4) for a in G for b in G))
Y1=np.kron(I4,sy)                                  # orientation qubit
def dbl(M): return np.kron((M+M.conj())/2,I2)+np.kron((M-M.conj())/2,sy)   # one-site or two-site with Y on the first site, see below
two=lambda a,b:np.kron(a,b)
Mx=two(Ar,Al); My=two(Au,Ad)
check('y-bond real, x-bond not real',np.allclose(My.imag,0) and abs(Mx.imag).max()>.1)
check('doubled bond and field terms are real',all(abs(dbl(M).imag).max()<1e-14 for M in (Mx,My,Ar,Al,Au,Ad,G[5])))
check('control: without the orientation qubit the x-bond breaks time reversal',not np.allclose(Mx,Mx.conj()))
n=4; site={(0,0):0,(1,0):1,(0,1):2,(1,1):3}
def op(d):
    M=np.eye(1)
    for j in range(n): M=np.kron(M,d.get(j,I4))
    return M
def prod(a,i,b,j): return op({i:a})@op({j:b})
sg=lambda o,a:a if o>0 else a.conj()
Wp={}
for (x,y),r in site.items():
    a,b,c=site[((x+1)%2,y)],site[((x+1)%2,(y+1)%2)],site[(x,(y+1)%2)]
    Wp[r]=op({r:G[1]@G[3]})@op({a:G[2]@G[3]})@op({b:G[4]@G[2]})@op({c:G[1]@G[4]})
check('plaquette operators real, square 1',all(abs(w.imag).max()<1e-14 and np.allclose(w@w,np.eye(256)) for w in Wp.values()))
lat=Lat(2,2)
def spin_H(o,J=1.,hop=None):
    H=np.zeros((256,256),complex)
    for (x,y),r in site.items():
        rx,ry=site[((x+1)%2,y)],site[(x,(y+1)%2)]
        H+=.5*op({r:G[5]})+.5*prod(Au,r,Ad,ry)+.5*(J if r==0 else 1)*prod(sg(o[r],Ar),r,sg(o[r],Al),rx)
    if hop is not None: H+=.25*np.cos(hop)*Wp[0]+.5*np.sin(hop)*op({0:sg(o[0],Ar)})
    return H
idx=lambda o:np.array([[o[site[(x,y)]] for y in range(2)] for x in range(2)])
def fermi(o,s0,hop=None):
    out=[]; seen=set()
    for bits in itertools.product((1,-1),repeat=8):
        ux=np.array(bits[:4],float).reshape(2,2); uy=np.array(bits[4:],float).reshape(2,2); ext=None; J=ux.copy()
        if hop is not None:
            if bits[0]<0: continue
            w=ux[0,1]*uy[0,0]*uy[1,0]; J=ux.copy(); J[0,0]=0; ext=(.5*np.cos(hop)*w,np.sin(hop),0,'e' if o[0]>0 else 'f')
        # one representative for each gauge class: signs fixed on three bonds of a tree
        if hop is None and not (ux[0,0]>0 and uy[0,0]>0 and uy[1,0]>0): continue
        if hop is not None and not (ux[0,1]>0 and uy[0,0]>0 and uy[1,0]>0): continue
        A=lat.A(J,uy,idx(o),ext=ext); E=np.sort(np.linalg.eigvalsh(1j*A))[len(A)//2:]; par=pfsign(A)
        want=s0*np.prod(ux)*np.prod(uy)*par
        for k in itertools.product((0,1),repeat=len(E)):
            if par==0 and k[0]: continue      # a zero mode: both parities have the same energies
            if par==0 or (-1)**sum(k)==want: out.append(sum(e*(q-.5) for e,q in zip(E,k)))
    return np.sort(out)
for hop in (None,.9,2.3):   # not pi/2: there one link mode is free and both parities have the same levels
    res={}
    for s0 in (1,-1):
        w=0.
        for o in itertools.product((1,-1),repeat=4):
            f=fermi(o,s0,hop); e=np.linalg.eigvalsh(spin_H(o,0. if hop is not None else 1.,hop)); w=max(w,abs(f-e).max() if len(f)==256 else 9.)
        res[s0]=w
    g=min(res,key=res.get); check('levels, %s: 16 patterns x 256 levels agree'%('at rest' if hop is None else 'hop angle %.2f'%hop),res[g]<1e-10,'error %.1e'%res[g])
    check('  control: with the wrong fermion parity they disagree',res[-g]>1e-2,'error %.2f'%res[-g])
o=(1,-1,-1,1); H=spin_H(o)
check('fluxes conserved for a mixed pattern',all(np.allclose(H@w,w@H) for w in Wp.values()))
done()
