# Set one: tests (floating point) of the lemmas of Sections 3 to 5 on small systems, with controls that must fail. About 270 MB.
import numpy as np, itertools, math, sys, resource
from numpy.linalg import eigh
bad=0
def control(name,refused,info=''):
    global bad
    if not refused: bad+=1
    print(('control refused ' if refused else 'FAIL control accepted ')+name,info)
def ck(name,ok,info=''):
    global bad
    if not ok: bad+=1
    print(('pass ' if ok else 'FAIL ')+name,info)
def b0(x):   # y tanh y = x/4 (x = U/T), returns tanh(y)/y
    lo,hi=0.0,x/4+2
    for _ in range(200):
        m=(lo+hi)/2
        if m*math.tanh(m)<x/4: lo=m
        else: hi=m
    return math.tanh(lo)/lo
# T1 convexity of X=w tanh w -> tanh w / w
w=np.linspace(1e-3,12,20001); X=w*np.tanh(w); Y=np.tanh(w)/w
sl=np.diff(Y)/np.diff(X); ck('T1 convex',(np.diff(sl)>-1e-9).all(),'min second difference %.1e'%np.diff(sl).min())
# T2 ring of 4 rotors, sectors of total charge: Tr e^{-(H-v)/T} <= Tr e^{-H/T}; Falk-Bruch in the tilted state
def ring(M,nr=4):
    st={}
    for n in itertools.product(range(-M,M+1),repeat=nr): st.setdefault(sum(n),[]).append(n)
    return st
def sector(sts,U,J):
    idx={n:i for i,n in enumerate(sts)}; N=len(sts)
    H=np.diag([U/2*sum(a*a for a in n) for n in sts]).astype(float); hop={}
    for x,y in [(0,1),(1,2),(2,3),(3,0)]:
        K=np.zeros((N,N))
        for n,i in idx.items():
            m=list(n); m[x]+=1; m[y]-=1; j=idx.get(tuple(m))
            if j is not None: K[i,j]+=.5; K[j,i]+=.5
        H-=J*K
        if (x,y) in ((0,1),(2,3)): hop[(x,y)]=K
    return H,hop
G4=(1/2+1/4+1/2)/4
worst=1e9; ctrl=-1e9
for U,J,T,M in [(1.5,1,.5,4),(2,1,1,4),(4,1,.7,3),(2,2,.5,4),(1.5,1,.35,4),(3,1,1.5,4)]:
    st=ring(M); secs=[sector(s,U,J) for q,s in st.items() if len(s)>1]
    lz=[eigh(H)[0] for H,_ in secs]; e0=min(l[0] for l in lz)
    Z=sum(np.exp(-(l-e0)/T).sum() for l in lz)
    for S in (1,2):
        for t,mu in [(.2,.3),(.5,1.),(.3,2.),(.7,.5)]:
            for fac in (1.,0.):
                c=J*t*mu*4   # Gamma_B = 2*2
                const=S*c*(b0(U/T)/(2*(1+mu))-fac*T*G4/(J*(1-t)))
                Zv=0
                for H,h in secs:
                    I=np.eye(len(H)); A=.5*I+.5*h[(0,1)]
                    if S==2: A=A+.5*I+.5*h[(2,3)]
                    l=eigh(H+c/(2*(1+mu))*A)[0]; Zv+=np.exp(-(l-const-e0)/T).sum()
                r=T*math.log(Zv/Z)/(c*S)
                if fac==1.: worst=min(worst,-r)
                else: ctrl=max(ctrl,r)
ck('T2 free-energy inequality',worst>=0,'smallest slack/(J t mu Gam) %.4f'%worst)
control('T2 without the thermal cost',ctrl>0,'violated by %.4f'%ctrl)
# T3 heavy variable: E exp(F(0)-F(tau)) <= exp(U/2 tau sup|grad F|^2); two rotors
def rot(M): 
    n=np.arange(-M,M+1); d=2*M+1; u=np.zeros((d,d)); u[np.arange(1,d),np.arange(d-1)]=1; return np.diag(n.astype(float)),u,np.eye(d)
nn,u,I=rot(9); big=[]
u1=np.kron(u,I);u2=np.kron(I,u);n1=np.kron(nn,I);n2=np.kron(I,nn)
def fexp(A,c):
    l,v=eigh(A); return (v*np.exp(c*l))@v.T
for U,J,T in [(1,1,.5),(2,3,1.),(.5,1,.4)]:
    H=U/2*(n1@n1+n2@n2)-J/2*(u1@u2.T+u1.T@u2)-.3*(u1+u1.T)
    l,v=eigh(H); Z=np.exp(-(l-l[0])/T).sum()
    for lam in (.5,1.5):
        F=lam*((u1+u1.T)/2+(u2+u2.T)/2)/2; Ep=fexp(F,1.);Em=fexp(F,-1.)
        for s in (.1,.3,.5):
            A=(v*np.exp(-(1-s)*(l-l[0])/T))@v.T; B=(v*np.exp(-s*(l-l[0])/T))@v.T
            val=np.trace(A@Em@B@Ep)/Z; bd=math.exp(U/2*s/T*lam**2/2); big.append(math.log(val)/math.log(bd))
ck('T3 heavy',max(big)<=1,'largest ln/ln bound %.3f'%max(big))
control('T3 with 0.4 of the exponent',max(big)>.4)
# T4 one rotor in a double well: Hilbert-Schmidt closeness, energy bound, rate bound for 3001 times
rat=[];hs=[];en=[];life=[]
n=np.arange(-60,61); d=len(n); K=2048; th=2*np.pi*np.arange(K)/K
def mult(f): 
    c=np.fft.fft(f)/K; return np.array([[c[(a-b)%K] for b in n] for a in n])
def smooth(x): x=np.clip(x,0,1); return x*x*(3-2*x)
for U,J,T in [(1,4,.8),(1,10,1.),(2,20,2.),(.5,8,1.5)]:
    Vp=J*(1-np.cos(2*th)); H=np.diag(U/2*n.astype(float)**2)+mult(Vp).real
    l,v=eigh(H); p=np.exp(-l/T); Z=p.sum(); p/=Z
    rho=(v*p)@v.T; rh=(v*np.sqrt(p))@v.T
    dist=np.abs((th+np.pi)%(2*np.pi)-np.pi)          # distance to the well at 0
    chi=smooth((1.45-dist)/.2); g=np.where((dist>1.2)&(dist<1.5),1.,0.)
    g=np.maximum(g,0)+np.where(dist<=1.2,smooth((dist-1.1)/.1),0)+np.where(dist>=1.5,smooth((1.6-dist)/.1),0)
    dc=np.gradient(chi,th[1]); dg=np.gradient(g,th[1]); Zs=((dist>1.1)&(dist<1.6)).astype(float)
    E=lambda f: np.trace(rho@mult(f)).real
    C=mult(chi); Pg=E(g*g); ED=E(dc**2); EG=E(dg**2); pk=E(chi**2)
    X=C@rh-rh@C; hs.append(np.sum(np.abs(X)**2)/(U/T/4*ED))
    tau=rh@mult(g*g)@rh; LamV=math.log(1+math.sqrt(4*math.pi*T/U))+J/T
    en.append(np.trace(tau@H).real/(2*T*Pg*(1+math.log(1/Pg)+LamV)))
    bound=math.sqrt(4/U*2*T*Pg*(1+math.log(1/Pg)+LamV)+4*EG)*math.sqrt(ED)*U
    sg=rh@mult(chi**2)@rh; sE=v.T@sg@v; cE=v.T@C@v; vals=[]
    ts=np.linspace(0,60,3001)
    for t in ts:
        ph=np.exp(-1j*l*t); vals.append(np.sum((ph[:,None]*sE*ph.conj()[None,:])*cE.T).real)
    vals=np.array(vals); rat.append(np.abs(np.diff(vals)/np.diff(ts)).max()/bound); life.append((vals[0]-vals.min())/vals[0])
ck('T4a Hilbert-Schmidt',max(hs)<=1+1e-9,'ratios '+' '.join('%.3f'%x for x in hs))
control('T4a with 0.3 of the constant',max(hs)>.3)
ck('T4b energy in the boundary set',max(en)<=1,'ratios '+' '.join('%.3f'%x for x in en))
ck('T4c rate',max(rat)<=1,'ratios '+' '.join('%.4f'%x for x in rat)+' ; loss up to t=60: '+' '.join('%.1e'%x for x in life))
# T5 Lemma 6 and Section 4 for a ring of 3 rotors, total charge 0, angles th3=0 on a grid; twist 2 pi x/3; winding by principal differences
M=9; sts=[(a,b,-a-b) for a in range(-M,M+1) for b in range(-M,M+1) if abs(a+b)<=M]; H0,_=None,None
idx={q:i for i,q in enumerate(sts)}; NN=len(sts); g=36; al=2*np.pi*(np.arange(g)+.5)/g; A1,A2=[z.ravel() for z in np.meshgrid(al,al,indexing='ij')]
Ph=np.exp(1j*(np.outer(A1,[q[0] for q in sts])+np.outer(A2,[q[1] for q in sts])))/g     # rows: angles; Ph^* Ph = 1
wrap=lambda z:(z+np.pi)%(2*np.pi)-np.pi
def wind(a,b): return np.rint((wrap(b-a)+wrap(-b)+wrap(a))/(2*np.pi)).astype(int)
tw=2*np.pi/3; W=wind(A1,A2); W1=wind(A1-2*tw,A2-tw)            # th_x -> th_x + tw x with th_3 moved back to 0 (x=1,2,3)
r0=[];r1=[];r2=[];r3=[];cur=[]
for U,J,T in [(1,1,1),(.5,1,.7),(2,1,1.5),(.3,2,1)]:
    H=np.diag([U/2*sum(z*z for z in q) for q in sts]).astype(float)
    for x,y in [(0,1),(1,2),(2,0)]:
        for q,i in idx.items():
            m=list(q); m[x]+=1; m[y]-=1; j=idx.get(tuple(m))
            if j is not None: H[i,j]-=J/2; H[j,i]-=J/2
    l,v=eigh(H); l0=l[0]; p=np.exp(-(l-l0)/T); Z=p.sum(); R=np.abs(Ph@(v*np.sqrt(p/Z)))**2; dens=R.sum(1)
    p1=dens[W==1].sum(); Om=dens[(W==0)&(W1==1)].sum(); Tk=3*J*(1-math.cos(tw)); r1.append(p1/(Om*math.exp(-Tk/T))); r0.append(p1/Om)
    rh=(v*np.sqrt(p/Z))@v.T; X=Ph.conj().T*(W==1)@Ph; sg=rh@X@rh/p1
    ds=np.einsum('ij,jk,ik->i',Ph,sg,Ph.conj(),optimize=True).real; I=J/3*(np.sin(A2-A1)+np.sin(-A2)+np.sin(A1)); cI=(ds*I).sum(); cur.append(cI)
    es=np.linalg.eigvalsh(sg); es=es[es>1e-14]; S=(es*np.log(es)).sum()+(np.trace(sg@H).real-l0)/T+math.log(Z)
    r2.append(S/math.log(1/p1)); r3.append(3*math.sin(tw)*cI/(Tk+T*math.log(1/p1)))
ck('T5a sector weight',min(r1)>=1,'p_1/bound '+' '.join('%.2f'%x for x in r1))
control('T5a without the price of the twist',min(r0)<1,'p_1/P(Omega) from %.3f to %.3f'%(min(r0),max(r0)))
ck('T5b entropy',0<=min(r2) and max(r2)<=1,'S(sigma|rho)/ln(1/p) '+' '.join('%.3f'%x for x in r2))
ck('T5c current, upper bound',max(r3)<=1 and min(cur)>0,'current in sigma_1 '+' '.join('%.3f'%x for x in cur)+' ; / bound '+' '.join('%.3f'%x for x in r3))
print('RESULT','PASS' if bad==0 else 'FAIL %d'%bad,'maxrss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
