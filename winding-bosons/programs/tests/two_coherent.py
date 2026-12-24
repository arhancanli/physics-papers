# Set two. The estimate of Lemma 7.2: matrix elements of a hopping term between coherent states of a slab of n spins, for random directions. Controls: larger exponents must fail.
import itertools, math, sys
import numpy as np
rng=np.random.default_rng(11); bad=[]; P=[np.array([[0,1],[1,0]],complex)/2,np.array([[0,-1j],[1j,0]])/2,np.diag([.5+0j,-.5])]
def total(n): return [sum(np.kron(np.kron(np.eye(2**i),s),np.eye(2**(n-1-i))) for i in range(n)) for s in P]
def direction(near=None):
    v=rng.normal(size=3) if near is None else near+rng.normal(size=3)*rng.choice([.1,.4,1.]); return v/np.linalg.norm(v)
worst=-9; ctrl=-9; over=-9; octl=-9; tests=0
for n in range(2,8):
    S=total(n); C=sum(s@s for s in S); lower=np.zeros((2**n,2**n),complex); Sm=P[0]-1j*P[1]
    f=lambda o,x: np.kron(np.kron(np.eye(2**x),o),np.eye(2**(n-1-x)))
    inner=f(Sm.conj().T,0)@f(Sm,1); inner=inner+inner.conj().T; outer=f(Sm,0)+f(Sm,0).conj().T
    def frame(J,v):
        # orthonormal basis of {total spin J, component J along v}: the states |J,v,alpha>
        M=sum(a*s for a,s in zip(v,S)); w,U=np.linalg.eigh(M+C*1e-3); return U[:,abs(w-(J+1e-3*J*(J+1)))<1e-7]
    Js=[n/2-i for i in range(int(n//2)+1)]
    for t in range(700):
        J=Js[int(rng.integers(0,min(3,len(Js))))]; v=direction(); u=direction(v); Jp=float(rng.choice([j for j in Js if abs(j-J)<=1])); a,b=frame(J,v),frame(Jp,u)
        if a.shape[1]==0 or b.shape[1]==0: continue
        z,zp=2*J/n*complex(v[0],-v[1]),2*Jp/n*complex(u[0],-u[1]); r=abs(z-zp); tests+=1
        for h in (inner,outer):
            k=np.linalg.norm(a.conj().T@h@b,2)
            if k>1e-13: worst=max(worst,math.log(k)+n*r*r/8-r); ctrl=max(ctrl,math.log(k)+n*r*r/2-r)
        if J==Jp:
            k=np.linalg.norm(a.conj().T@b,2)
            if k>1e-13: over=max(over,math.log(k)+n*r*r/8); octl=max(octl,math.log(k)+n*r*r/6)
print('tests %d; hopping term: largest log(element/bound) %.4f, control exponent 1/2: %.4f; overlap: %.1e, control exponent 1/6: %.4f'%(tests,worst,ctrl,over,octl))
if not(tests>2000 and worst<=1e-9 and over<=1e-9 and ctrl>0 and octl>0): bad.append('coherent')
# Hoeffding step of Lemma 7.1: weight of m in |J,v> when A > beta and |z| <= rho
hit=0; w2=-9
for n in (10,20,40):
    for J2 in range(n%2,n+1,2):
        J=J2/2
        for c in np.linspace(0,1,41):
            for m2 in range(-J2,J2+1,2):
                m=m2/2; pr=math.comb(J2,int(J+m))*((1+c)/2)**(J+m)*((1-c)/2)**(J-m); A=4/n**2*(J*(J+1)-m*m); eta=A-(2*J/n)**2*(1-c*c)-2/n
                if eta>0 and pr>0: hit+=1; w2=max(w2,math.log(pr)+eta*eta*n/8)
print('slab step: cases %d, largest log(weight/bound) %.4f'%(hit,w2)); 
if not(hit>1000 and w2<=1e-9): bad.append('slab step')
print('RESULT PASS' if not bad else 'RESULT FAIL %s'%bad); sys.exit(1 if bad else 0)
