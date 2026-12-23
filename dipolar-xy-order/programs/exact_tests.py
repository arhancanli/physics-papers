# The inequalities of the paper on exactly diagonalised small systems (tori with 7 to 9 sites), in floating point.  Illustration, no part of the proof.
import sys
import numpy as np
rng=np.random.default_rng(5); names=['zz two-sided','double commutator','twist with condensate','convexity step','bound for a mode','energy','field']; worst=np.zeros(7); ident=0.; ctrl=np.zeros(2)
def test(a,b,t,h,beta):
    global ident,ctrl
    V=a*b;D=1<<V;P=[(i,j) for i in range(a) for j in range(b)];st=np.arange(D);bit=np.array([(st>>k)&1 for k in range(V)]);dif=lambda x,y:((P[y][0]-P[x][0])%a,(P[y][1]-P[x][1])%b); H=np.diag(-h*(bit.sum(0)-V/2.)).astype(float)
    for x in range(V):
        for y in range(V):
            if x!=y and t[dif(x,y)]>0: s=st[(bit[x]==0)&(bit[y]==1)];H[s^(1<<x)^(1<<y),s]-=t[dif(x,y)]
    e,U=np.linalg.eigh(H);e-=e[0];w=np.exp(-beta*e);Z=w.sum();R=(U*w)@U.T/Z;T=1/beta;Sm=[]
    for x in range(V): m=np.zeros((D,D));s=st[bit[x]==1];m[s^(1<<x),s]=1;Sm.append(m)
    sz=bit-.5;dg=np.diag(R);m=float(dg@sz[0]);zb=-2*m;r=.5+m;G={};ZZ={};nz=[d for d in P if d!=(0,0)]
    for y in range(V): d=dif(0,y);G[d]=float(np.sum(R*(Sm[0].T@Sm[y]).T));ZZ[d]=4*float(dg@(sz[0]*sz[y]))
    z=sum(t.values());E=sum(t[d]*G[d] for d in nz);ang=lambda q,d:2*np.pi*(q[0]*d[0]/a+q[1]*d[1]/b);res=[max((abs(ZZ[d]-zb*zb)-1e-11)/(4*G[d]**2+1e-13) for d in nz)]; ctrl[0]=max(ctrl[0],max(abs(ZZ[d]-zb*zb)/(4*G[d]**2+1e-13)*4 for d in nz))
    Sq={q:U.T@(sum(np.exp(-1j*ang(q,P[x]))*Sm[x] for x in range(V))/np.sqrt(V))@U for q in P};xs,ws=np.polynomial.legendre.leggauss(14);pn=[0,1e-4,1e-3,.004,.015,.05,.15,.5];pn=np.array(pn+[1-u for u in pn[-2::-1]])*beta;ta=np.concatenate([l+(g-l)*(xs+1)/2 for l,g in zip(pn[:-1],pn[1:])]);wt=np.concatenate([ws*(g-l)/2 for l,g in zip(pn[:-1],pn[1:])])
    F=lambda q:np.array([np.exp(-(beta-u)*e)@np.abs(Sq[q])**2@np.exp(-u*e)/Z for u in ta]);F0=F((0,0));al={q:sum(G[d]*np.cos(ang(q,d)) for d in P) for q in P};a0=al[0,0];n0=a0/V;c0=a0+zb;r2=r3=r4=r5=0.
    M=lambda q:2*E-sum(t[d]*np.cos(ang(q,d))*ZZ[d] for d in nz)-h*zb
    for q in P:
        A2=np.abs(Sq[q])**2;spec=float(((np.exp(-beta*e)[:,None]-np.exp(-beta*e)[None,:])*(e[None,:]-e[:,None])*A2).sum())/Z
        ident=max(ident,abs(spec-M(q)));bd=2*E+4*r*E-zb*zb*sum(t[d]*np.cos(ang(q,d)) for d in nz)-h*zb;r4=max(r4,M(q)/bd);ctrl[1]=max(ctrl[1],(M(q)-bd-2*h*zb)/z)
        if q==(0,0): continue
        eps=sum(t[d]*(1-np.cos(ang(q,d))) for d in nz);eq=sum(t[d]*(1-np.cos(ang(q,d)))*G[d] for d in nz);lam=lambda k:sum(t[d]*np.cos(ang(k,d))*(1-np.cos(ang(q,d))) for d in nz);ident=max(ident,abs(eq-sum(al[k]*lam(k) for k in P)/V));B=float(np.sum(wt*F(q)*F0[::-1]))
        if eps<1e-9: continue
        r2=max(r2,B*eps**2/(V*eq));aq=al[q];cq=aq+zb;r3=max(r3,(cq*a0+aq*c0)/(np.sqrt(B*(M(q)*c0+M((0,0))*cq))+2*T*B));Dq=eq/(n0*eps*eps);r5=max(r5,(2*aq+zb)/(np.sqrt(Dq*(M(q)*c0+M((0,0))*cq)/a0)+2*T*Dq))
    s=-r*np.log(r)-(1-r)*np.log(1-r);m0=r*(1-r);tau=T*s;en=(z*m0-tau)/E if E>0 else 0;fi=max(-h/(z*(zb+x)+(E-z*m0+tau)/x) for x in r*np.array([.05,.1,.3,.6,1.])); return np.array(res+[r4,r2,r3,r5,en,fi])
def even(a,b,f):
    t={(i,j):0. for i in range(a) for j in range(b)}
    for i in range(a):
        for j in range(b):
            if (i,j)!=(0,0): t[i,j]=t[(-i)%a,(-j)%b]=f(i,j)
    return t
dip=lambda a,b,s:even(a,b,lambda i,j:sum(((i+a*u)**2+s*(i+a*u)*(j+b*v)+(j+b*v)**2)**-1.5 for u in range(-20,21) for v in range(-20,21)))
cases=[('triangular, nearest neighbours, 3x3',3,3,even(3,3,lambda i,j:1. if (i,j) in((1,0),(0,1),(1,2),(2,1),(2,0),(0,2)) else 0.)),('triangular, r^-3 periodised, 3x3',3,3,dip(3,3,1)),('square, r^-3 periodised, 2x4',2,4,dip(2,4,0)),('random even hopping, 3x3',3,3,None),('random even hopping, 2x4',2,4,None),('random even hopping, 1x7',1,7,None)]
for nm,a,b,t in cases:
    w=np.zeros(7)
    for k in range(6): tt=t or even(a,b,lambda i,j:rng.random()**3 if rng.random()<.7 else 0.);z=sum(tt.values());w=np.maximum(w,test(a,b,tt,-rng.random()*1.1*z,np.exp(rng.uniform(-1,2.5))/max(z,.1)*2))
    print(nm+': '+', '.join('%s %.4f'%x for x in zip(names,w)),flush=True);worst=np.maximum(worst,w)
print('largest ratios left/right: '+', '.join('%s %.4f'%x for x in zip(names,worst)));print('identities (commutator against spectral sum, e_q against the modes): largest error %.1e'%ident);print('controls: zz bound with G^2/4 in place of G^2 violated, ratio %.2f; double commutator with the wrong sign of the field term violated, by up to %.2f z'%tuple(ctrl))
good=worst.max()<=1+1e-9 and ident<1e-7 and ctrl[0]>1.01 and ctrl[1]>.01;print('RESULT exact_tests '+('OK' if good else 'FAIL'));sys.exit(0 if good else 1)
