"""Numerical tests of formulas in the paper; not part of the proof. Double precision.
 1. Lemma 4.2 and Lemma 4.3 on small rings, by complete diagonalisation, at T=0 and T=0.7; two controls outside the hypotheses.
 2. The polynomial (8.2) for the on-site part of the double commutator.
 3. The de Finetti-type bound (9.2) for the star against the exact lowest eigenvalue."""
import sys, itertools, numpy as np
ok=True
def spin(S): m=np.arange(S,-S-1,-1.); U=np.diag(np.sqrt(S*(S+1)-m[1:]*(m[1:]+1)),1); return (U+U.T)/2,(U-U.T)/2,np.diag(m)     # X, iY, Z
def site(o,i,L): q=len(o); return np.kron(np.kron(np.eye(q**i),o),np.eye(q**(L-1-i)))
def ring(name,S,L,J,K,P,far=0.,must=True):
    """original frame; Z_p of the paper has momentum p+pi here"""
    global ok
    X,Y,Z=spin(S); q=len(X); s2=lambda o,i,k: site(o,i,L)@site(o,(i+k)%L,L); ex=lambda i,k,J,K: -J*s2(X,i,k)+J*s2(Y,i,k)+K*s2(Z,i,k)
    H=sum(ex(i,1,J,K)+ex(i,2,-far,far) for i in range(L))+sum(site(np.diag(P),i,L) for i in range(L)); w,V=np.linalg.eigh(H); w=w-w[0]; W=2*np.diag(X@np.diag(P)@X-.5*(X@X@np.diag(P)+np.diag(P)@X@X)); worst=[]; formula=0.
    for T in (0.,.7):
        b=np.exp(-w/T) if T else (w<1e-9)*1.; b/=b.sum(); av=lambda M: float((V*(M@V)).sum(0)@b)
        a=av(ex(0,1,-1,0)); c=-av(s2(Z,0,1)); wv=av(site(np.diag(W),0,L)); mx=0.   # one bond and one site suffice by translation invariance
        for lab,ops,g in (('Z',Z,K),('X',X,J)):
            for k in range(L):
                p=2*np.pi*k/L; gam=np.cos(p)
                if 1-gam<1e-9: continue
                sgn=[(-1.)**i if lab=='Z' else 1. for i in range(L)]; U=V.reshape((q,)*L+(-1,)); O=sum(np.exp(1j*p*i)*sgn[i]*np.moveaxis(np.tensordot(ops,U,(1,i)),0,i) for i in range(L)).reshape(V.shape); a2=(V.T@O.real)**2+(V.T@O.imag)**2; a2/=L; dw=w[:,None]-w[None,:]; ss=float((a2@b).sum()); dc=float((a2*dw@b).sum()+(a2.T*dw@b).sum())
                f=2*J*a*(1+gam) if lab=='Z' else wv+2*(J*a/2+K*c+gam*(K*a/2+J*c)); formula=max(formula,abs(dc-f)); bound=T/(2*g*(1-gam))+np.sqrt(max(dc,0)/(8*g*(1-gam)))
                if bound>1e-9: mx=max(mx,ss/bound)
                if T==0: chi=float((a2[1:,0]/w[1:]).sum()); worst.append(chi*4*g*(1-gam))
        worst.append(mx)
    m=max(worst); good=(m<=1+1e-9)==must and (formula<1e-8 or not must); ok&=good; print('  %-34s largest ratio to the bound %.3f'%(name,m),'commutator formulas exact to %.0e'%max(formula,1e-16) if must else 'violated, as it should be','ok' if good else 'UNEXPECTED')
print('1. infrared bounds'); n=np.arange(2.5,-3,-1); D=np.array([1.,0,1.])
m=np.arange(2.,-3,-1)
if 'large' in sys.argv: ring('S=5/2 L=4, quartic',2.5,4,1,1,-13/3*n**2+15/24*n**4)   # 1296 states, needs more memory
ring('S=2 L=4, quartic',2,4,1,1,-3*m**2+.7*m**4); ring('S=2 L=4, quartic, J=1 K=0.6',2,4,1,.6,-3*m**2+.7*m**4); ring('S=1 L=6, J=1 K=1.3',1,6,1,1.3,.4*D); ring('S=3/2 L=4, j=0.2 v=0.95',1.5,4,.2,.95,np.array([2.25,.25,.25,2.25]))
ring('control: second neighbours',1,6,1,1.3,.4*D,far=.8,must=False); ring('control: odd ring',1,5,1,1.3,.4*D,must=False)
print('2. on-site commutator'); worst=0
for S in (2,2.5,3,11):
    X,_,Z=spin(S); n=np.diag(Z); k,m2=3.,.5; P=np.diag(k*S*S*(n*n/S/S-m2)**2); t=n*n/S/S; sg=(S+1)/S; worst=max(worst,abs(np.diag(2*X@P@X-X@X@P-P@X@X)-k*(S*S*(6*sg*t-10*t*t-2*m2*sg+6*m2*t)+sg-5*t)).max())
ok&=worst<1e-9; print('  largest deviation %.0e'%worst)
print('3. star bound in high dimension, S=3/2, j=1/5'); X,Y,Z=spin(1.5); n=np.diag(Z)
def star(v,d,j=.2):
    N=2*d; occ=[(a,b,c,N-a-b-c) for a in range(N+1) for b in range(N+1-a) for c in range(N+1-a-b)]; idx={(i,o):k for k,(i,o) in enumerate((i,o) for i in range(4) for o in occ)}; M=len(idx); D=np.zeros(M); R=[];C=[];U=[]; b=[3.,4.,3.]
    for (i,o),k in idx.items():
        L=sum(x*y for x,y in zip(o,n)); D[k]=n[i]**2/2+sum(x*y*y for x,y in zip(o,n))/(4*d)+v*n[i]*L/(2*d)
        for l in range(3):                                              # leaf l+1 -> l (S+), centre i -> i+1 (S-), and back
            if i<3 and o[l+1]: q=list(o); q[l+1]-=1; q[l]+=1; h=j/(4*d)*np.sqrt(b[i]*b[l]*o[l+1]*(o[l]+1)); m=idx[(i+1,tuple(q))]; R+=[k,m]; C+=[m,k]; U+=[h,h]
    R,C,U=map(np.array,(R,C,U)); u=np.ones(M); c=D.max()+.1
    for _ in range(6000): u=(c-D)*u+np.bincount(R,weights=U*u[C],minlength=M); u/=np.linalg.norm(u)
    return u@(D*u)-u@np.bincount(R,weights=U*u[C],minlength=M)
for v,e in ((.95,-.023380),(0.,-.010394)):
    for d in (3,6,9): lam=star(v,d); low=(1+2/d)*e-3.5/d; good=low<=lam<=e+1e-5; ok&=good; print('  v=%.2f d=%d: bound (9.2) %.4f <= lowest eigenvalue %.5f <= e(j,v) = %.5f'%(v,d,low,lam,e),'ok' if good else 'UNEXPECTED')
print('RESULT identities:','PASSED' if ok else 'FAILED'); sys.exit(0 if ok else 1)
