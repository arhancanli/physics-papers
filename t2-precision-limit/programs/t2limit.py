# t2limit.py: tests of the limits on T2 and T1 precision (Bloch equations, one spin pool). numpy and scipy, one thread, below 280 MB, floating point
# except part 2 (rational numbers). Written from the equations of motion alone; derivatives are differences of the magnetisation itself.
import numpy as np, resource, sys, time
from fractions import Fraction as Fr
from scipy.linalg import expm
from scipy.special import wofz
from scipy.optimize import minimize, minimize_scalar, brentq
t0=time.time(); rng=np.random.default_rng(20270101); good=True
def test(name,cond,info=''):
    global good; good&=bool(cond); print(('ok ' if cond else 'BROKEN ')+name+': '+str(info),flush=True)
def rot(ax,al):
    ax=np.asarray(ax,float)/np.linalg.norm(ax); K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]]); return np.eye(3)+np.sin(al)*K+(1-np.cos(al))*K@K
xg,wg=np.polynomial.legendre.leggauss(7); xg=(xg+1)/2; wg=wg/2
def traj(seq,T1,T2,M0,Ms,off=0.,sc=1.):
    # seq: list of (pulse axis, pulse angle, tau, Omega). Returns M at the Gauss nodes, the weights, and M at the end
    M=np.array(Ms,float); out=[];W=[];cache={}
    for ax,al,tau,O in seq:
        if al: M=rot(ax,al*sc)@M
        key=(tau,)+tuple(O)
        if key not in cache:
            x,y,z=O[0]*sc,O[1]*sc,O[2]+off
            A=np.array([[-1/T2,-z,y,0],[z,-1/T2,-x,0],[-y,x,-1/T1,M0/T1],[0,0,0,0.]]); cache[key]=expm(A[None]*(tau*np.append(xg,1.))[:,None,None])
        v=cache[key]@np.append(M,1.); out.append(v[:-1,:3]);W.append(wg*tau);M=v[-1,:3]
    return np.concatenate(out),np.concatenate(W),M
c=lambda V:V[...,0]+1j*V[...,1]
def left(d,N,W):   # information left for d when the directions N are unknown
    s=np.sqrt(W);R=lambda v:np.concatenate([v.real*s,v.imag*s]);A=np.stack([R(n) for n in N],1);A=A/np.maximum(np.linalg.norm(A,axis=0),1e-300)
    b=R(d);x=np.linalg.lstsq(A,b,rcond=1e-9)[0];return float(np.sum((b-A@x)**2))
h=1e-4
def fd(seq,T1,T2,M0,Ms,**k):
    M,W,E=traj(seq,T1,T2,M0,Ms,**k);r=[]
    for a,b in ((0,1),(1,0)):
        p=traj(seq,T1*np.exp(a*h),T2*np.exp(b*h),M0,Ms,**k);m=traj(seq,T1*np.exp(-a*h),T2*np.exp(-b*h),M0,Ms,**k);r+=[(p[0]-m[0])/2/h,(p[2]-m[2])/2/h]
    return M,W,E,r[0],r[1],r[2],r[3]
def rseq(T1,T2,K):
    q=[]
    for _ in range(K): q.append((rng.normal(size=3),rng.choice([0,1])*rng.uniform(0,np.pi),float(rng.exponential(.4)*min(T1,T2)),tuple(rng.normal(size=3)*rng.choice([0,1,5])/np.sqrt(T1*T2))))
    return q
# optional arguments: the parts to run (1 to 5); without arguments all parts
run=set(sys.argv[1:]) or set('12345')
def G(x): e=np.exp(-2*x);a=(1-e)/2;b=(1-e*(1+2*x))/4;d=(1-e*(1+2*x+2*x*x))/4;return d-b*b/a
def se(r):
    o=minimize(lambda v:-16*(1-np.exp(-v[1]))**2*G(v[0])/(v[1]+r*v[0]),[3.5,1.4],method='Nelder-Mead',options=dict(xatol=1e-7,fatol=1e-12));return -o.fun,o.x
if '1' in run:
    print('part 1: identities for arbitrary sequences, any start state, any scan length')
    e2=e1=0;s2=s1=s12=0;bad=9
    for n in range(36):
        T1,M0=rng.uniform(.5,3),rng.uniform(.5,2);T2=T1*rng.uniform(.05,1.9);r=T2/T1;C2=M0**2*r/4;Ms=rng.normal(size=3)*rng.choice([.3,1,4])*M0 if n%3 else np.array([0,0,M0])
        seq=[(x[0],x[1]*(j==0),x[2]/4,x[3]) for x in rseq(T1,T2,int(rng.integers(3,26))) for j in range(4)];M,W,E,D,DE,D1,D1E=fd(seq,T1,T2,M0,Ms);L=W.sum();w=M[:,2]-M0/2;n2=Ms@Ms
        l2=W@abs(c(D)-c(M)/2)**2;r2=C2*L/4+T2/8*(n2-E@E)-T2/2*DE@DE-r*(W@(D[:,2]**2+w**2/4))
        g=D1[:,2]+M[:,2]/2;l1=W@abs(c(D1)+c(M)/2)**2;r1=r*(W@(w*g-g**2))+T2/2*(n2/4-(D1E+E/2)@(D1E+E/2))
        e2=max(e2,abs(l2-r2)/l2);e1=max(e1,abs(l1-r1)/l1);bad=min(bad,abs(l2-(r2+.3*C2*L/4))/l2)
        I2,I1=left(c(D),[c(M)],W),left(c(D1),[c(M)],W);s2=max(s2,I2/(C2*L/4+T2*n2/8));s1=max(s1,I1/(C2*L/4+T2*n2/4));s12=max(s12,(I1+I2)/(C2*L/4+T2*n2/4))
    test('identity for T2, 36 random sequences, relative error',e2<1e-6,'%.1e'%e2);test('identity for T1, 36 random sequences, relative error',e1<1e-6,'%.1e'%e1)
    test('same identity with a rate constant 1.3 times too large (must fail)',bad>1e-4,'smallest error %.1e'%bad)
    test('largest information over bound: T2, T1, sum',max(s2,s1,s12)<=1,'%.3f %.3f %.3f'%(s2,s1,s12))
    sv=0
    for n in range(10):  # voxel: several positions with own offset, own drive strength and complex weight of modulus at most one; one sequence
        T1,M0=1.,1.;T2=rng.uniform(.05,1.);C2=T2/4;seq=rseq(T1,T2,10);k=4;p=rng.dirichlet(np.ones(k));S=[0,0,0]
        for j in range(k):
            o=fd(seq,T1,T2,M0,[0,0,1.],off=rng.normal()*3/T2,sc=rng.uniform(.5,1.3));f=p[j]*rng.uniform(.3,1)*np.exp(2j*np.pi*rng.uniform());W=o[1];S=[a+f*c(b) for a,b in zip(S,(o[0],o[3],o[5]))]
        L=W.sum();sv=max(sv,left(S[1],[S[0]],W)/(C2*L/4+T2/8),(left(S[1],[S[0]],W)+left(S[2],[S[0]],W))/(C2*L/4+T2/4))
    test('voxel with a spread of offsets and drive strengths, largest information over bound',sv<=1,'%.3f'%sv)
    # a short scan from equilibrium: one 90 degree pulse, decay. The rate C^2/4 without the start term is broken, the bound with it is met
    T1,T2=50.,1.;o=fd([((0,1,0),np.pi/2,.5,(0,0,0.))]*1+[((1,0,0),0.,.5,(0,0,0.))]*15,T1,T2,1.,[0,0,1.]);L=o[1].sum();I=left(c(o[3]),[c(o[0])],o[1]);C2=T2/T1/4
    test('short scan from equilibrium against the rate C^2/4 alone (must fail)',I>C2*L/4,'%.2f times'%(I/(C2*L/4)));test('the same scan against the bound with the start term',.7<I/(C2*L/4+T2/8)<=1,'%.4f'%(I/(C2*L/4+T2/8)))
if '2' in run:
    print('part 2: two constant drives, five unknowns, rational numbers')
    def solve(A,b):
        A=[list(r)+[x] for r,x in zip(A,b)];n=len(b)
        for i in range(n):
            p=next(j for j in range(i,n) if A[j][i]!=0);A[i],A[p]=A[p],A[i];A[i]=[x/A[i][i] for x in A[i]]
            for j in range(n):
                if j!=i: A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
        return [r[-1] for r in A]
    def drive(T1,T2,w,o):  # rows: ln T2, ln M0, phase, ln T1, offset; columns: the two quadratures
        A=[[-1/T2,-o,Fr(0)],[o,-1/T2,-w],[Fr(0),w,-1/T1]];M=solve(A,[0,0,-1/T1]);x,y,z=M
        d2=solve(A,[-x/T2,-y/T2,Fr(0)]);d1=solve(A,[Fr(0),Fr(0),-(z-1)/T1]);do=solve(A,[y,-x,Fr(0)]);return [d2[:2],[x,y],[-y,x],d1[:2],do[:2]]
    def exact(ds):
        J=[[sum(p*(G[i][0]*G[j][0]+G[i][1]*G[j][1]) for p,G in ds) for j in range(5)] for i in range(5)]
        for k in range(4,0,-1):
            if J[k][k]>0: J=[[J[i][j]-J[i][k]*J[k][j]/J[k][k] for j in range(5)] for i in range(5)]
        return J[0][0]
    for T1,w in ((Fr(2),Fr(1)),(Fr(8),Fr(1,2)),(Fr(25,2),Fr(2,5))):
        T2=Fr(1);C2=T2/T1/4;P=lambda e:[(Fr(1,2),drive(T1,T2,w,s+e)) for s in (1,-1)]
        X=[drive(T1,T2,w*Fr(3),Fr(0)),drive(T1,T2,w/2,Fr(0)),drive(T1,T2,w*2,Fr(3))]
        mix=lambda e,ep:[(p*(1-ep),G) for p,G in P(e)]+[(ep/3,G) for G in X]
        v=exact(P(0))/(C2/4);test('T1/T2 = %s, two drives, all five unknown, share of the limit'%T1,v==1,v)
        v=exact(P(Fr(1,10)));test('T1/T2 = %s, the same two drives with the centre off by 1/(10 T2) (must fail)'%T1,v==0,v)
        print('   with three extra drives, time share .05: centre off by 0, .02, .05, .1 (units 1/T2):',['%.3f'%float(exact(mix(Fr(e,100),Fr(1,20)))/(C2/4)) for e in (0,2,5,10)])
        q=[float(exact(mix(Fr(1,10**(2*k)),Fr(1,10**k)))/(C2/4)) for k in (1,2,3,4)];test('extra time share 10^-k, centre off by 10^-2k: share tends to one',q[0]<q[1]<q[2]<q[3] and q[3]>.999,['%.5f'%x for x in q])
if '3' in run:
    print('part 3: spin-echo train with ideal refocusing: 90 degrees, echoes for x T2, recovery u T1')
    u=minimize_scalar(lambda u:-2*(1-np.exp(-u))**2/u,bounds=(.5,3),method='bounded');print('   T2/T1 -> 0: %.4f at u = %.3f'%(-u.fun,u.x))
    for r in (.01,.02,.05,65/781,.1,.2,.5,1.): v,x=se(r);print('   T2/T1 %.4f share %.5f  x %.2f  u %.2f  factor left in time %.2f, in standard deviation %.4f'%(r,v,x[0],x[1],1/v,v**-.5))
    T1,T2=.781,.065;S0,x=se(T2/T1);ne=124;ec=x[0]*T2/ne;cyc=[((0,1,0),np.pi/2,ec/2,(0,0,0.))]+[((1,0,0),np.pi,ec if j<ne-1 else ec/2,(0,0,0.)) for j in range(ne)]+[((1,0,0),0.,x[1]*T1,(0,0,0.))]
    f=[];Wn=None
    for off in (0.,40.,-90.):  # rad/s
        q=[traj(cyc*3,T1*a,T2*b,1.,[0,0,1.],off=off+dd) for a,b,dd in ((1,1,0),(1,np.exp(h),0),(1,np.exp(-h),0),(np.exp(h),1,0),(np.exp(-h),1,0),(1,1,.01),(1,1,-.01))];n3=len(q[0][1])//3;W=q[0][1][-n3:].copy();W[-7:]=0;V=[c(a[0][-n3:]) for a in q]
        f.append(left((V[1]-V[2])/2/h,[V[0],1j*V[0],(V[3]-V[4])/2/h,(V[5]-V[6])/.02],W)/(ne*ec+x[1]*T1)/(T2/T1/16))
    test('Bloch simulation of the train (T1 781 ms, T2 65 ms, 124 echoes 2 ms apart, offsets 0, 6.4, -14.3 Hz) against the formula %.4f'%S0,max(abs(np.array(f)-S0))<5e-3,np.round(f,4))
if '4' in run:
    T1,T2=.781,.065;S0=se(T2/T1)[0]
    print('part 4: constant drives (any number, any strength and offset, any split of the time) in a field with Gaussian spread; T1 781 ms, T2 65 ms')
    def sig(T1,T2,Wd,Dl,sg):
        k=np.sqrt(1+Wd**2*T1*T2);q=Dl*T2
        if sg==0: return Wd*T2*(1-1j*q)/(k*k+q*q)
        z=wofz((q+1j*k)/(sg*T2*2**.5));p=np.sqrt(np.pi/2)/(sg*T2);return Wd*T2*p*(z.real/k-1j*z.imag)
    def steady(sH):  # value of the best design: minimax over (a,b), bracketed from both sides
        sg=2*np.pi*sH;s=np.exp(np.linspace(np.log(.02),np.log(3e3),260));q=np.concatenate([np.linspace(0,4,241),np.linspace(4.05,6+5*sg*T2,150)]);Wd,Dl=np.meshgrid(np.sqrt(s/T1/T2),q/T2);Wd=Wd.ravel();Dl=Dl.ravel();e=np.exp(h)
        m=sig(T1,T2,Wd,Dl,sg);d=(sig(T1,T2*e,Wd,Dl,sg)-sig(T1,T2/e,Wd,Dl,sg))/2/h;g=(sig(T1*e,T2,Wd,Dl,sg)-sig(T1/e,T2,Wd,Dl,sg))/2/h;K=(T2/T1/16)**.5;m,d,g=m/K,d/K,g/K
        F=lambda v,i=slice(None):abs(d[i]-v[0]*m[i]-v[1]*g[i])**2
        idx=[int(np.argmin(abs(Wd**2*T1*T2-a)+abs(Dl*T2-b))) for a,b in ((2,1),(6,0),(.5,0),(6,2),(30,3))];v=np.array([.5,0.]);hi=9.
        for it in range(60):
            I=np.array(idx);o=minimize(lambda y:y[2],np.append(v,F(v,I).max()),jac=lambda y:np.array([0,0,1.]),method='SLSQP',constraints=[dict(type='ineq',fun=lambda y:y[2]-F(y,I),jac=lambda y:np.stack([2*((d[I]-y[0]*m[I]-y[1]*g[I]).conj()*m[I]).real,2*((d[I]-y[0]*m[I]-y[1]*g[I]).conj()*g[I]).real,np.ones(len(I))],1))],options=dict(maxiter=200,ftol=1e-12))
            v=o.x[:2];al=F(v);hi=min(hi,al.max());j=int(np.argmax(al))
            if al[j]-o.x[2]<1e-5 or j in idx: break
            idx.append(j)
        act=[(round(float(Wd[i]**2*T1*T2),2),round(float(Dl[i]*T2),2)) for i in idx if F(v,i)>o.x[2]-1e-4];return o.x[2],hi,act
    gap=0;tab=[]
    for sH in (0,.1,.25,.5,1,1.5,2,4,8):
        lo,hi,act=steady(sH);gap=max(gap,hi-lo);tab.append(lo);print('   spread %.2f Hz (times T2, in radians: %.2f): share between %.4f and %.4f; drives (s, |q|) %s'%(sH,2*np.pi*sH*T2,lo,hi,act))
    test('bracket closes, and no spread gives the full limit',gap<2e-3 and abs(tab[0]-1)<2e-3,'widest %.1e'%gap)
    cr=brentq(lambda x:steady(x)[0]-S0,1,2,xtol=1e-3);test('constant drives equal the spin-echo train at a spread between 1 and 2 Hz',1<cr<2,'%.2f Hz, spread times T2 %.2f'%(cr,2*np.pi*cr*T2))
if '5' in run:
    T1,T2=.781,.065;S0=se(T2/T1)[0]
    print('part 5: common steady states, reception during the whole repetition time; T1 781 ms, T2 65 ms; share of the T2 limit')
    def bss(TR,al,th,T1,T2):
        E=np.diag([np.exp(-TR/T2)]*2+[np.exp(-TR/T1)]);A=rot((1,0,0),al);M=np.linalg.solve(np.eye(3)-A@E@rot((0,0,1),th),A@np.array([0,0,1-np.exp(-TR/T1)]));return c(M)
    def bscore(TR,al,ths):
        N=[[],[],[],[],[]];W=[];t=xg*TR;D=np.exp(-t/T2);e=np.exp(h)
        for th in ths:
            m=bss(TR,al,th,T1,T2);d=(bss(TR,al,th,T1,T2*e)-bss(TR,al,th,T1,T2/e))/2/h;g=(bss(TR,al,th,T1*e,T2)-bss(TR,al,th,T1/e,T2))/2/h;o=(bss(TR,al,th+h,T1,T2)-bss(TR,al,th-h,T1,T2))/2/h*TR
            for a,b in zip(N,(D*(d+t/T2*m),D*m,1j*D*m,D*g,D*(o+1j*t*m))): a.append(b)
            W.append(wg/len(ths))
        N=[np.concatenate(a) for a in N];return left(N[0],N[1:],np.concatenate(W))/(T2/T1/16)
    TR=.0045;b=bscore(TR,np.sqrt(2/T1/T2)*TR,[TR/T2,-TR/T2]);test('pair of balanced steady states, phase increment +-TR/T2 = %.2f deg, flip %.2f deg, TR 4.5 ms'%(np.degrees(TR/T2),np.degrees(np.sqrt(2/T1/T2)*TR)),b>.99,'%.4f'%b)
    pl={}
    for TR in (.0045,.01):
        o=max(((bscore(TR,np.radians(a),2*np.pi*np.arange(8)/8+sh),a,sh) for a in np.arange(2,90,2.) for sh in (0,np.pi/16,np.pi/8)));pl[TR]=o[0];print('   eight equally spaced phase increments, one flip angle, TR %.1f ms: best %.3f at flip %d deg'%(TR*1e3,o[0],o[1]))
    def gre(TR,al,inc,runs,N=720):   # gradient-spoiled: uniform dephasing psi per TR; quadratic RF phase shifts psi by inc (degrees, multiples of 1/2) each TR
        psi=2*np.pi*np.arange(N)/N;k=int(round(inc*N/360));T=np.array(runs);E1=np.exp(-TR/T[:,:1]);E2=np.exp(-TR/T[:,1:]);m=np.zeros((len(T),N),complex);z=np.ones((len(T),N));ca,sa=np.cos(al),np.sin(al);ph=np.exp(1j*psi)
        for j in range(int(7*T1/TR)):
            y=m.imag;m,z=m.real+1j*(ca*y-sa*z),sa*y+ca*z;S=m.mean(1);m=np.roll(m*ph*E2,k,1);z=np.roll(z*E1+1-E1,k,1)
        return S
    def gscore(TR,al,inc,known):
        e=np.exp(h);t=xg*TR;D=np.exp(-t/T2);N=[[],[],[],[]]
        for s in (1,-1):
            m,p,q,a,b=gre(TR,al,s*inc,[(T1,T2),(T1,T2*e),(T1,T2/e),(T1*e,T2),(T1/e,T2)])
            for A,B in zip(N,(D*((p-q)/2/h+t/T2*m),D*m,1j*D*m,D*(a-b)/2/h)): A.append(B)
        N=[np.concatenate(a) for a in N];return left(N[0],N[1:3] if known else N[1:],np.tile(wg/2,2))/(T2/T1/16)
    g=[gscore(.005,np.radians(18),2.,k) for k in (True,False)];print('   gradient-spoiled pair, increments +-2 deg, flip 18 deg, TR 5 ms: %.4f with T1 known, %.4f with T1 unknown (field offset known)'%tuple(g))
    go=max((gscore(.005,np.radians(a),i,True),a,i) for a in (8,12,18,24,30,36,45,60) for i in (.5,1.,1.5,2,2.5,3,4,6));print('   the same family, best on a grid, T1 known: %.3f at flip %d deg, increments +-%.1f deg'%go)
    S=gre(.005,np.radians(30),117.,[(T1,T2)])[0];er=np.sin(np.radians(30))*(1-np.exp(-.005/T1))/(1-np.cos(np.radians(30))*np.exp(-.005/T1));print('   check of the spoiled steady state: increment 117 deg, flip 30 deg: %.5f; ideal spoiling %.5f'%(abs(S),er))
pk=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024);good&=pk<280;print('time %d s, peak %d MB (limit 280)'%(time.time()-t0,pk))
print('RESULT ALL PASSED' if good else 'RESULT BROKEN')
