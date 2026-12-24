# Set two. (A) Lemma 5.1 and Lemma 6.2 on the torus 4 x 4; (B) the collective measurement of Section 11 on a ring of 8 sites, integrated in time. Controls must fail.
import math, sys
import numpy as np
bad=[]
def ladder(n):
    out=[]
    for x in range(n):
        m=np.zeros((2**n,2**n),np.float32 if n>10 else float); s=np.arange(2**n); up=s[(s>>x)&1==1]; m[up^(1<<x),up]=1; out.append(m)
    return out
# A: torus 4 x 4, two windows of two layers; in the basis of S^1 the operator D is diagonal (fast Hadamard transform)
import scipy.sparse as sp
from scipy.sparse.linalg import eigsh
V=16; bonds=[(4*i+j,4*((i+1)%4)+j) for i in range(4) for j in range(4)]+[(4*i+j,4*i+(j+1)%4) for i in range(4) for j in range(4)]; al_=np.arange(1<<V); cnt=np.array([bin(s).count('1') for s in al_]); levels=[]
for N in range(5,12):
    st=al_[cnt==N]; rows=[];cols=[]
    for x,y in bonds:
        k=np.nonzero(((st>>x)^(st>>y))&1)[0]; rows.append(np.searchsorted(st,st[k]^((1<<x)|(1<<y)))); cols.append(k)
    h_=sp.csr_matrix((-np.ones(sum(map(len,rows))),(np.concatenate(rows),np.concatenate(cols))),shape=(len(st),)*2); w,u=eigsh(h_,k=6,which='SA',v0=1+.1*np.sin(np.arange(len(st))*1.7),tol=1e-11); o=np.argsort(w)
    for t in range(6):
        f=np.zeros(1<<V); f[st]=u[:,o[t]]; levels.append((w[o[t]],t==5,f))
E=min(x[0] for x in levels); cut=min(x[0] for x in levels if x[1])                 # only eigenvectors below cut are used
def hadamard(f):
    f=f.reshape((2,)*V)
    for ax in range(V): p,m=np.take(f,0,ax),np.take(f,1,ax); f=np.stack([p+m,p-m],ax)/math.sqrt(2)
    return f.ravel()
sgn=np.array([.5-((al_>>x)&1) for x in range(V)]); M=2; size=8; D=2/size*(sgn[:8].sum(0)-sgn[8:].sum(0)); v=2/size; q=4/4*(2*M/3+1/(3*M)); err=math.sqrt(2*16*v*v/q); tail=-99; tc=-99; cases=0
# Lemma 5.1 in the ground state and as a form on the listed low states
low_=[(e,hadamard(f)) for e,_,f in levels if e<cut-1e-6]; F=np.array([f for _,f in low_]); en=np.array([e for e,_ in low_])-E; G=np.diag(en)-(F*D*D)@F.T/q; sl=np.linalg.eigvalsh(G+err*np.eye(len(en)))[0]; ct=np.linalg.eigvalsh(G)[0]
for e in (0.,.5,1.,float(cut-E-1e-6)):
    P=F[en<=e+1e-9]
    for beta in (1.25,1.5,1.75,2.):
        Q=P[:,D>=beta-1e-9]; val=np.linalg.norm(Q@Q.T,2)
        for alp in np.linspace(.2,beta,40)[:-1]:
            for k in np.linspace(.05,6,80):
                Rm=32*math.sinh(k*v)**2
                s=1-q*(e+Rm+err)/alp**2
                if s>0: cases+=1; tail=max(tail,math.log(val)+math.log(s)+2*k*(beta-alp))
                s=1-q*e/alp**2
                if s>0: tc=max(tc,math.log(val)+math.log(s)+2*k*(beta-alp))
print('A torus 4x4: %d low states up to %.3f above E; form H-E-D^2/q+error at least %.4f, control without the error term %.4f; tail in %d cases: log(value/bound) at most %.3f, control without the double commutator and the error %.3f'%(len(en),cut-E,sl,ct,cases,tail,tc))
if not(sl>=0 and ct<0 and cases>20 and tail<=0<tc): bad.append('A')
# B
n=8; low=ladder(n); H=-sum(low[x].T@low[(x+1)%n]+low[(x+1)%n].T@low[x] for x in range(n)); E=np.linalg.eigvalsh(H)[0]; l=4; dim=2**n; Id=np.eye(dim)
D=np.diag([1.,2,2,1])-np.diag([1.]*3,1)-np.diag([1.]*3,-1); e,W=np.linalg.eigh(D); lam=4*math.sin(math.pi/8)**2; K=np.maximum(e,lam); h=np.maximum(1-e/2,0); eta=np.diag([1.,-1,1,-1])
M=(W*(K*(1-np.sqrt(np.maximum(0,1-lam*h/K)))))@W.T; Kin=(W/K)@W.T; a=(W*(h/np.sqrt(K)))@W.T
pairop=[[.5*(low[x]@low[y].T+low[y].T@low[x]) for y in range(l)] for x in range(l)]; quad=lambda Q: sum(Q[x,y]*pairop[x][y] for x in range(l) for y in range(l)); quad2=lambda Q: .5*(quad(Q)+quad(Q).T)
def run(tau,steps=24):
    G=tau*(a+eta@a@eta)+1e-3*np.eye(l); g,R=np.linalg.eigh(G); modes=[math.sqrt(g[i])*sum(R[x,i]*low[x] for x in range(l)) for i in range(l)]; L=np.diag(G)/2
    def gen(O):
        out=0
        for m in modes:
            c=m.T@O-O@m.T; c2=m@O-O@m; out=out-.25*(m@c-c@m+m.T@c2-c2@m.T)
        return out
    def source(s):
        # gain and cost of Section 11 at time s: 2 Re tr[e^{-sL} C M] and 2 Re int_0^s tr[e^{(s'-s)L} C M K^-1 M] ds'
        ga=2*quad2(np.diag(np.exp(-s*L))@M); F=np.diag((1-np.exp(-s*L))/L); return ga,2*quad2((M@Kin@M)@F)
    pin=lam*l/4*(4/l**2)*quad(np.ones((l,l))); Y=[H+pin,0*H,0*H]; dt=1/steps
    for i in range(steps):
        s=i*dt; src=[source(s),source(s+dt/2),source(s+dt)]; f=lambda y,j:[gen(y[0]),gen(y[1])+src[j][0],gen(y[2])+src[j][1]]
        k1=f(Y,0); k2=f([y+dt/2*k for y,k in zip(Y,k1)],1); k3=f([y+dt/2*k for y,k in zip(Y,k2)],1); k4=f([y+dt*k for y,k in zip(Y,k3)],2); Y=[y+dt/6*(p+2*q+2*r+u) for y,p,q,r,u in zip(Y,k1,k2,k3,k4)]
    noise=.5*np.trace(M@Kin@M@np.linalg.inv(G)); low_=lambda O: np.linalg.eigvalsh(.5*(O+O.T))[0]
    return low_(Y[0]-E*Id-Y[1]+Y[2]+noise*Id),low_(Y[0]-E*Id-Y[1]+Y[2]),low_(Y[0]-E*Id-4*Y[1]+Y[2]+noise*Id)
r=[run(t) for t in (.02,.1,.3)]
for t,x in zip((.02,.1,.3),r): print('B collective measurement, tau=%.2f: smallest eigenvalue %.4f; controls: no cost of the measurement %.4f, gain x 4 %.4f'%(t,*x))
if not(min(x[0] for x in r)>=-1e-6 and min(x[1] for x in r)<-1e-3 and min(x[2] for x in r)<-1e-3): bad.append('B')
print('RESULT PASS' if not bad else 'RESULT FAIL %s'%bad); sys.exit(1 if bad else 0)
