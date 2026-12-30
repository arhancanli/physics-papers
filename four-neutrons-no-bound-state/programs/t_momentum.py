# Test of the pair inequality in MOMENTUM space with the printed strengths: own force, own operator algebra (explicit spin matrices), Fourier-Bessel integrals. Lowest eigenvalue of k^-1 (V+U) k^-1 must be >= -.05.
# This tests normalisation, the factors 1/(4 alpha), the phase between P and F wave and the constants together. Control: with the other sign of the F part the value for 3P2-3F2 is far below -.05.
import json, os, resource, sys
import numpy as np
from math import sqrt, pi, factorial
HERE=os.path.dirname(os.path.abspath(__file__)); GL=np.polynomial.legendre.leggauss
_d=json.load(open(HERE+'/data/strength.json')); AL=np.array([float(x) for x in _d['alpha']]); PR=[(ch['name'],t+1,l,np.array([float(x) for x in row])) for ch in _d['channels'] for t,cc in enumerate(ch['c']) for l,row in zip(ch['ls'],cc)]
CTL=[]
hc,m0,mc,Mn,al,mun=197.32705,134.9739,139.5675,939.56563,1/137.03599,-1.91304; h2m=hc*hc/Mn; c,r0,aw,f2,b=2.1,.5,.2,.075,4.27; mub=(m0+2*mc)/3/hc
TAB={(0,'c'):(-11.27028,3342.7664,1857.4367,0),(0,'l2'):(.12472,16.7780,9.0972,0),(1,'c'):(-7.62701,1811.5710,967.2603,1847.8059),(1,'l2'):(.06709,342.0669,185.4713,-615.2339),(1,'t'):(1.07985,0,-190.0949,-811.2040),(1,'ls'):(-.62697,-570.5571,-309.3605,819.1222),(1,'ls2'):(.74129,9.3418,5.0652,-376.4384)}
Yf=lambda m,r:np.exp(-m*r)/(m*r)*(1-np.exp(-c*r*r)); Tf=lambda m,r:(1+3/(m*r)+3/(m*r)**2)*np.exp(-m*r)/(m*r)*(1-np.exp(-c*r*r))**2
W=lambda r:1/(1+np.exp((r-r0)/aw)); v=lambda k,r:TAB[k][0]*Tf(mub,r)**2+(TAB[k][1]+mub*r*TAB[k][2]+(mub*r)**2*TAB[k][3])*W(r)
ope=f2*(m0/mc)**2*m0/3; mu0=m0/hc
def Fd(r): x=b*r; return b**3*(1/16+x/16+x*x/48)*np.exp(-x)
def Ft3(r):
    x=b*r; p=1-(1+x+x**2/2+x**3/6+x**4/24+x**5/144)*np.exp(-x); s=x**5*(1/120-1/144)*np.exp(-x)+sum(x**n/factorial(n) for n in range(6,40))*np.exp(-x); return np.where(x<3,s,p)/r**3
kM=-al*hc*(hc/Mn)**2/4*mun**2
def radial(S,r,mag):
    o={t:v((S,t),r) for (s,t) in TAB if s==S}; o['ss']=ope*Yf(mu0,r)+(kM*2/3*Fd(r) if mag else 0); o['T']=ope*Tf(mu0,r)+(kM*Ft3(r) if mag else 0); return o
# (A) equation (24) of the article: the starred Q follow from P, W and the pion term; a wrong mass, cut-off or pion factor would show here
W0=W(0.); dW=-W0*(1-W0)/aw
for k,(I,P,Q,R) in TAB.items():
    if k[1]=='t': continue
    d=(-3 if k[0]==0 else 1)*ope*c/mu0 if k[1]=='c' else 0.; print('eq.24',k,'Q table %.4f own %.4f'%(Q,-(P*dW+d)/(mub*W0)))
# (B) spin-angle functions with explicit spinors, S12 and L.S as matrices
def cg(j1,m1,j2,m2,J,M):
    if m1+m2!=M or abs(m1)>j1 or abs(m2)>j2 or abs(M)>J or J>j1+j2 or J<abs(j1-j2): return 0.
    f=factorial; pre=(2*J+1)*f(J+j1-j2)*f(J-j1+j2)*f(j1+j2-J)/f(j1+j2+J+1)*f(J+M)*f(J-M)*f(j1-m1)*f(j1+m1)*f(j2-m2)*f(j2+m2); s=0
    for k in range(0,j1+j2-J+1):
        q=[k,j1+j2-J-k,j1-m1-k,j2+m2-k,J-j2+m1+k,J-j1-m2+k]
        if min(q)>=0: s+=(-1)**k/np.prod([float(f(z)) for z in q])
    return sqrt(pre)*s
from scipy.special import lpmv, spherical_jn
def Y(l,m,ct,ph): a=abs(m); y=sqrt((2*l+1)/(4*pi)*factorial(l-a)/factorial(l+a))*lpmv(a,l,ct)*np.exp(1j*a*ph); return y if m>=0 else (-1)**a*np.conj(y)
CHI={1:np.array([[1,0],[0,0]],complex),0:np.array([[0,1],[1,0]],complex)/sqrt(2),-1:np.array([[0,0],[0,1]],complex)}
sig=[np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]]),np.array([[1,0],[0,-1]],complex)]
x,w=GL(16); ph=np.arange(24)*2*pi/24; CT,PH=np.meshgrid(x,ph,indexing='ij'); WW=np.repeat(w[:,None],24,1)*2*pi/24; n=np.array([np.sqrt(1-CT**2)*np.cos(PH),np.sqrt(1-CT**2)*np.sin(PH),CT])
sn=np.einsum('a...,aij->...ij',n,np.array(sig)); ss=sum(np.einsum('ij,kl->ikjl',s,s) for s in sig); Id=np.einsum('ij,kl->ikjl',np.eye(2),np.eye(2))
S12=3*np.einsum('...ij,...kl->...ikjl',sn,sn)-ss
def state(l,J,M): return sum(cg(l,M-ms,1,ms,J,M)*Y(l,M-ms,CT,PH)[...,None,None]*CHI[ms] for ms in (-1,0,1) if abs(M-ms)<=l)
me=lambda l,lp,J,M:np.einsum('xyij,xyijkl,xykl,xy->',np.conj(state(l,J,M)),S12,state(lp,J,M),WW)
def s12el(l,lp,J): return 6*sqrt(J*(J+1))/(2*J+1) if l!=lp else 2. if l==J else (-2*(J-1)/(2*J+1) if l==J-1 else -2*(J+2)/(2*J+1))
print('S12 formula against explicit matrices, largest difference %.1e'%max(abs(me(l,lp,J,M)-s12el(l,lp,J)) for J,ls in ((0,[1]),(1,[1]),(2,[1,3]),(3,[3]),(4,[3,5]),(5,[5]),(6,[5,7])) for l in ls for lp in ls for M in (0,min(J,2))), '; <3P2|S12|3F2> = %.6f'%me(1,3,2,1).real)
# (C) the pair inequality in momentum space
def gauss(ed,n): x,w=GL(n); return np.concatenate([(a+e)/2+(e-a)/2*x for a,e in zip(ed[:-1],ed[1:])]),np.concatenate([(e-a)/2*w for a,e in zip(ed[:-1],ed[1:])])
def mats(S,J,ls,mag,kg,wk,r,wr):
    o=radial(S,r,mag); B={l:spherical_jn(l,np.outer(kg,r)) for l in ls}; n=len(kg); A=np.zeros((n*len(ls),)*2)
    for i,l in enumerate(ls):
        for j,lp in enumerate(ls):
            if S==0: V=-3*o['ss']+o['c']+l*(l+1)*o['l2']
            else:
                V=s12el(l,lp,J)*(o['T']+o['t'])
                if l==lp: q=(J*(J+1)-l*(l+1)-2)/2; V=V+o['ss']+o['c']+l*(l+1)*o['l2']+q*o['ls']+q*q*o['ls2']
            A[i*n:(i+1)*n,j*n:(j+1)*n]=2/pi*(B[l]*(V/h2m*r*r*wr))@B[lp].T*np.sqrt(np.outer(wk,wk))
    return A
def test(kmax,nk,R,nr,mag,sel=None):
    ed=np.concatenate([[0],np.geomspace(2e-4,1.,14),np.linspace(1,kmax,int((kmax-1)/1.5)+2)[1:]]); kg,wk=gauss(ed,nk); r,wr=gauss(np.concatenate([np.linspace(0,8,41),np.linspace(8,R,int((R-8)/.5)+1)[1:]]),nr); out=[]
    ch=[('1S0',0,0,[0]),('1D2',0,2,[2]),('3P0',1,0,[1]),('3P2',1,2,[1,3])]+[('1L%d'%L,0,L,[L]) for L in (4,6,8,10)]+[('3J%d L=J'%J,1,J,[J]) for J in (1,3,5,7,9)]+[('3J%d L=J+-1'%J,1,J,[J-1,J+1]) for J in (4,6,8,10,12)]
    for nm,S,J,ls in ch:
        if sel and nm not in sel: continue
        A=mats(S,J,ls,mag,kg,wk,r,wr); e0=np.linalg.eigvalsh(A); U=0; Uf=0
        for t in dict.fromkeys(p[1] for p in PR if p[0]==nm):
            g=np.concatenate([kg**l*(np.exp(-np.outer(kg*kg,AL))@next(p[3] for p in PR if p[:3]==(nm,t,l)))*np.sqrt(wk) for l in ls]); U=U+np.outer(g,g); s=np.repeat([1,-1],len(kg)) if len(ls)==2 else 1; Uf=Uf+np.outer(g*s,g*s)
        e1=np.linalg.eigvalsh(A+U); out.append((nm,int((e0<-.0499).sum()),e0[0],e1[0])); print('  %-11s number of eigenvalues of k^-1 V k^-1 below -.0499: %d, lowest %.4f ; with U lowest %.5f'%out[-1],'(F sign changed: %.4f)'%(CTL.append(np.linalg.eigvalsh(A+Uf)[0]) or CTL[-1]) if nm=='3P2' else '',flush=True)
    return out
ALLR=[]
for mag in (True,False): print('magnetic term',mag); ALLR+=test(40.,10,30.,12,mag)
print('finer grid, larger k and R'); ALLR+=test(60.,14,45.,18,True,('1S0','1D2','3P0','3P2'))

lo=min(r[3] for r in ALLR); print('RESULT lowest value with U %.5f (allowed -.05), control with the other F sign %.4f'%(lo,max(CTL)),'OK' if lo>-.05 and max(CTL)<-.05 else 'FAIL','MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)))
