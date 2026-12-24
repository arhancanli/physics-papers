# Set one. (A) the one-site measurement of Section 4, by quadrature in the outcome; (B) the double commutators of Section 6 on slabs of 4 to 9 spins;
# (C) the averaged inequality of Section 4 before the choice of g, as an operator inequality on the torus 4 x 4 with a slab of two layers. Controls must fail.
import math, sys
import numpy as np, scipy.sparse as sp
from scipy.sparse.linalg import eigsh
bad=[]
def need(c,t):
    if not c: bad.append(t)
s1=np.array([[0,1],[1,0]])/2; s2=np.array([[0,-1j],[1j,0]])/2; s3=np.diag([.5,-.5]); sm=np.array([[0,0],[1,0]],float); sp_=sm.T; one=np.eye(2)
# A
err=0
for g in (.3,.8):
    q=(1+math.sqrt(1-g*g))/2; a,c=math.sqrt(q),math.sqrt(1-q); n=64; I=np.zeros((7,2,2),complex)
    for f in 2*math.pi*np.arange(n)/n:
        k=(a*one+c*(sp_*np.exp(-1j*f)+sm*np.exp(1j*f)))/math.sqrt(n); w=np.exp(-1j*f)/g
        for i,(o,z) in enumerate(((one,1),(one,w),(one,abs(w)**2),(sm,1),(sm,np.conj(w)),(s3@s3,1),(sm,w))): I[i]+=z*k@o@k
    want=[one,sm,one/g**2,q*sm,one/2,one/4,0*one]; err=max(err,max(abs(I[i]-want[i]).max() for i in range(7)))
print('A one-site measurement: largest deviation from the seven formulas %.1e'%err); need(err<1e-13,'A')
# B
def op(o,x,n): return np.kron(np.kron(np.eye(2**x),o),np.eye(2**(n-x-1)))
Y=[2j*(np.kron(s3,s2)+np.kron(s2,s3)),-2j*(np.kron(s3,s1)+np.kron(s1,s3))]; sg=[np.kron(s,one)+np.kron(one,s) for s in (s1,s2)]
Z=np.block([[sg[j]@Y[i]-Y[i]@sg[j] for j in (0,1)] for i in (0,1)]); nz=np.linalg.norm(Z,2); nc=np.linalg.norm(np.vstack(Y),2)
print('B block norm Z=%.12f (paper 3), column norm Y=%.12f (paper sqrt 2)'%(nz,nc)); need(abs(nz-3)<1e-12 and abs(nc-math.sqrt(2))<1e-12,'B norms')
rat=0; ratc=0
for n in range(4,10):
    hb=2/n; A=hb*hb*sum(np.linalg.matrix_power(sum(op(s,x,n) for x in range(n)),2) for s in (s1,s2)); ev,U=np.linalg.eigh(A)
    for inside in (True,False):
        if inside: h=op(sp_,0,n)@op(sm,1,n); h=h+h.conj().T; bound=hb*hb*(4*math.sqrt(2)+12+2*hb*(3*math.sqrt(2)+4))
        else: h=op(s1,0,n)*math.sqrt(2)*0+op(sp_,0,n)+op(sm,0,n); bound=hb*hb*(2*(math.sqrt(2)+2)+hb*(math.sqrt(2)+2))  # partner outside with its operator of norm 1, one component
        X=U.conj().T@h@U; D2=(ev[:,None]-ev[None,:])**2; v=np.linalg.norm(D2*X,2); rat=max(rat,v/bound); ratc=max(ratc,v/(bound*.25))
        for kap in (.5*n/8,n/8*.9):                                           # full remainder of Lemma 6.3: words of length n >= 4 included
            T=2*hb*kap; R=np.linalg.norm((np.cosh(kap*(ev[:,None]-ev[None,:]))-1)*X,2); need(R<=kap**2/2*bound+sum(T**j*math.comb(j+3,3) for j in range(4,60,2)),'B remainder')
print('B |ad^2 h|/bound: largest %.3f; control with a quarter of the bound: %.3f'%(rat,ratc)); need(rat<=1<ratc,'B double commutator')
# C
Lx=4; V=16; site=lambda i,j: (i%4)*4+(j%4); bonds=[(site(i,j),site(i+1,j)) for i in range(4) for j in range(4)]+[(site(i,j),site(i,j+1)) for i in range(4) for j in range(4)]
B=list(range(8)); inB=set(B); l=2
states={k:np.array([s for s in range(1<<V) if bin(s).count('1')==k]) for k in (6,7,8)}
def hop(x,y,st):
    # S^+_x S^-_y : moves a particle from y to x
    idx=np.nonzero(((st>>y)&1==1)&((st>>x)&1==0))[0]; new=st[idx]^((1<<x)|(1<<y)); return sp.csr_matrix((np.ones(len(idx)),(np.searchsorted(st,new),idx)),shape=(len(st),len(st)))
DB=np.zeros((8,8))
for x,y in bonds:
    if x in inB and y in inB: DB[x,x]+=1; DB[y,y]+=1; DB[x,y]-=1; DB[y,x]-=1
lam=min(4*math.sin(math.pi/(2*l))**2,4*math.sin(math.pi/4)**2); ee,W=np.linalg.eigh(DB); K=np.maximum(ee,lam); bb=.13
Phi=K*(1-np.sqrt(np.maximum(0,1-lam*(1-bb*ee)/K))); lowest={}; res=[]
for k,st in states.items():
    H=-sum(hop(x,y,st)+hop(y,x,st) for x,y in bonds); pair={(x,y):hop(y,x,st) for x in B for y in B if x!=y}      # S^-_x S^+_y
    XB=sum(hop(x,y,st)+hop(y,x,st) for x,y in bonds if x in inB and y in inB); XD=sum(hop(x,y,st)+hop(y,x,st) for x,y in bonds if (x in inB)!=(y in inB)); I=sp.identity(len(st),format='csr')
    lowest[k]=(H,pair,XB,XD,I)
E=eigsh(lowest[8][0],k=1,which='SA')[0][0]
def quad(M,k): return sum(M[x,y]*lowest[k][1][(x,y)] for x in B for y in B if x!=y)+.5*np.trace(M)*lowest[k][4]
for g2,scale in ((.02,1),(.1,1),(.35,1),(.35,2.5)):
    q=(1+math.sqrt(1-g2))/2; M=(W*(scale*Phi))@W.T; N=(W*(scale**2*Phi**2/K))@W.T; row=[]
    for noise in (1,0):
        low=1e9
        for k in states:
            H,_,XB,XD,I=lowest[k]; A=4/64*quad(np.ones((8,8)),k)
            S=H-E*I+(1-q*q)*XB+(1-q)*XD+lam*8/4*(q*q*A+(1-q*q)*2/8*I)-q*(2*q*quad(M,k)+(1-q)*np.trace(M)*I)+q*q*(quad(N,k)+noise*(1/g2-.5)*np.trace(N)*I)
            low=min(low,eigsh(S,k=1,which='SA',tol=1e-8)[0][0])
        row.append(low)
    res.append(row); print('C torus 4x4, slab of 2 layers, g^2=%.2f, M x %.1f: smallest eigenvalue %.4f; control without the cost of the measurement %.4f'%(g2,scale,row[0],row[1]))
need(min(r[0] for r in res)>-1e-7,'C'); need(min(r[1] for r in res)<-1e-3,'C control')
print('RESULT PASS' if not bad else 'RESULT FAIL %s'%bad); sys.exit(1 if bad else 0)
