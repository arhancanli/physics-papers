# (1) Proposition 3.4 on random abstract models; (2) numbers used in the proof for screened forces; (3) rough size of the constants. Floating point.
import itertools, math, sys
import numpy as np
rng=np.random.default_rng(7); ok=True
def models(C=5,trials=60):
    q=np.array([0,1,-1]); st=np.array(list(itertools.product(range(3),repeat=C))); ch=q[st].sum(1); worst=0.; wins=0
    for k in range(trials):
        small=k<trials//2; kap=10**rng.uniform(-3,-1.21)
        def neutral(m):
            s=np.array(list(itertools.product(range(3),repeat=m))); c=q[s].sum(1); A=rng.normal(size=(3**m,)*2); A=(A+A.T)*(c[:,None]==c[None,:]); return A/np.linalg.norm(A,2)
        a=[neutral(1) for _ in range(C)]; b=[neutral(2) for _ in range(C-1)]
        for m in a: m[0,:]=m[:,0]=0
        s1,s2=(kap/2*np.exp(-5),kap/4*np.exp(-10)) if small else (rng.uniform(.3,1.),rng.uniform(.1,.6))
        P=np.diag([1.,0,0])
        def build(c):             # sum over all families of disjoint blocks on the cells c..C-1
            if c==C: return np.eye(1)
            r=np.kron(P+s1*a[c],build(c+1)); return r+np.kron(s2*b[c],build(c+2)) if c+1<C else r
        X=build(0); nr=lambda Q:abs(np.linalg.eigvalsh(X[np.ix_(ch==Q,ch==Q)])).max(); r=max(nr(Q) for Q in range(-C,C+1) if Q)/nr(0)
        if small: worst=max(worst,r/np.sqrt(kap))
        else: wins+=r>=1
    return worst,wins,trials//2
w,c,n=models(); ok&=w<=1 and c>0
print('MODELS kappa <= 1/16: largest value of (norm in charged sectors)/(norm in the neutral sector)/sqrt(kappa) = %.2e, must be <= 1; control with large corrections: a charged sector wins in %d of %d cases'%(w,c,n))
s=1+sum((24*j*j+2)*math.exp(-j) for j in range(1,200)); ok&=s<=50 and 26*math.e<=71; print('SUMS sum exp(-|c|) = %.3f <= 50, 26 e = %.2f <= 71'%(s,26*math.e))
for mu,R in ((1.,3.),(.3,10.),(.05,40.),(.01,300.)):
    V=sum((24*j*j+2)*2/(R*j)*math.exp(-mu*R*j/2) for j in range(1,20000)); B=208/(mu*mu*R**3); ok&=V<=B; print('V mu=%g R=%g: %.4f <= %.4f'%(mu,R,V,B))
C3=4*math.exp(6); D=math.exp(5)*C3; lQ=math.log(142)+29+27*math.log(4*D); d=.1; beta=(27*lQ+math.log(2*math.e*100*32))/d; R=math.sqrt(1536*beta*(54*lQ+20+8*beta)); need=208*beta*64*D*(4*D+1)   # 8 beta: exp(4 int 1/|x|) grows like exp(8 beta), -8 being the ground state energy for charge 4
print('SCREENED delta=0.1: beta about %.0e, R about %.0e Bohr radii, mu^2 R^3 about %.0e, so R about %.0e if mu R = 1'%(beta,R,need,need))
g1=.7285                          # lowest excitation of helium, 2.9037-2.1752, numbers from the literature
eta=1/(16*math.exp(5)); beta=2*math.log(1/eta)/g1; eps=eta**3/(2*beta); row=2*16*(6/5)**3*(4*math.pi/3)/576
# |W| <= 2 (4 r0)^2 (6/5)^3 /|c-c'|^3 with r0 = R/24; sum over a cubic crystal with M atoms: (4 pi/3) ln M / R^3
R3=1e6
for _ in range(200): R3=24*math.log(R3)*row/(eps/2)
print('COULOMB eta about %.0e, beta about %.0f, eps_1 about %.0e, row sum about %.2f (ln M)/R, so ln M <= about %.0e R; M = R^24 is reached at R about %.0e Bohr radii; Step 4 (iii) with Step 5 needs R about %.0e Bohr radii'%(eta,beta,eps,row,eps/2/row,R3,24*2*192*128/eps))
a=.3*(9*math.pi/4)**(2/3); b=.75/math.pi*(9*math.pi/4)**(1/3); rs=2*a/b
print('BACKGROUND plane waves in a uniform background: lowest energy per electron %.4f Hartree at density %.4f'%(-b*b/4/a,3/(4*math.pi*rs**3)))
print('RESULT',('PASS' if ok else 'FAIL'))
