"""Lower bound for n_0 at nu = 0, d = 3, for every even L >= 6 (t = 1): second program, every term rounded outward by 1e-13 and every sum by 1e-8.
n_0/2 >= e - S_L(e), worst case e = e0 = 1/8 - T ln2/12. For L > 300: terms without a zero component <= integral <= upper Riemann sum; planes and lines through 0 are added."""
import numpy as np, math, resource, sys
TS=[.05,.1,.2,.3,.4,.5,.6]; nT=len(TS); TABLE=[.124,.114,.094,.074,.055,.035,.016]; UP=1+1e-13; DN=1-1e-13
def need(msg,ok): global bad; bad+=(not ok); print('ok  ' if ok else 'FAIL',msg,flush=True)
bad=0
def F(a,e,T):                                   # a = 1-c rounded down -> F rounded up; F=0 where c<=0
    a=a*DN; c=np.maximum(1-a+1e-15,0.); return c*(.5*np.sqrt((e+4*e*e*c)/a)+T/(12*a))*UP
def dF(a,e):
    a=a*DN; c=np.maximum(1-a+1e-15,0.); return .25*c*(1+8*e*c)/np.sqrt((e+4*e*e*c)*a)*UP
e0=[1/8-T*math.log(2)/12+1e-15 for T in TS]
def acc(a,w): return np.array([(F(a,e,T)*w).sum() for e,T in zip(e0,TS)]+[(dF(a,e)*w).sum() for e in e0])*(1+1e-8)
def s2(x): return (2/3)*np.sin(x/2)**2
def box(pts,w):                                 # sum over all (i,j,k) of pts^3, only i>=j>=k with multiplicity; the point with a=0 left out
    n=len(pts); S=np.zeros(2*nT); q=s2(pts); J,K=np.tril_indices(n); A=q[J]+q[K]; W=w[J]*w[K]*np.where(J==K,1,2)
    for i in range(n):                          # i = largest; multiplicity: ordered (j,k) pairs times places of i
        m=(i+1)*(i+2)//2; j=J[:m]; k=K[:m]; a=A[:m]+q[i]
        mult=np.where(j<i,3.,np.where(k<i,1.5,1.))*W[:m]*w[i]
        ok=a>0; S+=acc(a[ok],mult[ok])
    return S
def exact(L): n=L//2; w=np.full(n+1,2.); w[0]=w[n]=1; return box(2*math.pi/L*np.arange(n+1),w)/L**3
def faces(L):                                   # exactly one or two components zero
    n=L//2; q=s2(2*math.pi/L*np.arange(1,n+1)); w=np.full(n,2.); w[-1]=1; S=3*acc(q,w)
    for b in range(0,n,50): S=S+3*acc(np.add.outer(q[b:b+50],q).ravel(),np.outer(w[b:b+50],w).ravel())
    return S/L**3
# brute-force check of the bookkeeping at L=8
g=2*math.pi/8*np.arange(8); a=(s2(g)[:,None,None]+s2(g)[None,:,None]+s2(g)[None,None,:]).ravel(); a=a[a>1e-12]
need('sum with multiplicities = plain sum, L=8',np.allclose(acc(a,np.ones(len(a)))/512,exact(8),rtol=1e-7))
L1,L2,M=300,1400,600
worst=np.full(nT,9.); slope=np.full(nT,9.); at=[0]*nT
def use(S,L):
    global slope
    for i in range(nT):
        v=2*(e0[i]-S[i])-1e-12
        if v<worst[i]: worst[i]=v; at[i]=L
    slope=np.minimum(slope,1-S[nT:])
for L in range(6,L1+1,2): use(exact(L),L)
print('6<=L<=%d'%L1,worst.round(5))
h=math.pi/M; I=box(h*np.arange(M),np.ones(M))/M**3      # every cell with its corner nearest to 0
for i,(T,e) in enumerate(zip(TS,e0)):                   # cell at 0: a >= |p|^2 (1-h^2/12)/6 ; integral over the octant of the ball of radius sqrt3 h
    k=6/(1-h*h/12); R=math.sqrt(3)*h
    I[i]+=(.5*math.sqrt((e+4*e*e)*k)*math.pi/4*R*R+T/12*k*math.pi/2*R)/math.pi**3*1.001
    I[nT+i]+=.25*(1+8*e)/math.sqrt(e)*math.sqrt(k)*math.pi/4*R*R/math.pi**3*1.001
for L in range(L1+2,L2+1,2): use(I+faces(L),L)
L=L2; R=L/math.sqrt(2); A=1.5*math.pi**2; S=I.copy()    # L > L2 : a >= 2|p|^2/(3 pi^2)
def far(co,ct): # co/|p| + ct/|p|^2 on 3 planes (4 quadrants) and 3 lines (2 halves)
    return 12/L**3*(co*L/2/math.pi*math.pi/2*R+ct*(L/2/math.pi)**2*(.5+math.pi/2*math.log(R)))+6/L**3*(co*L/2/math.pi*(1+math.log(L/2))+ct*(L/2/math.pi)**2*math.pi**2/6)
for i,(T,e) in enumerate(zip(TS,e0)): S[i]+=far(.5*math.sqrt((e+4*e*e)*A),T/12*A)*1.001; S[nT+i]+=far(.25*(1+8*e)/math.sqrt(e)*math.sqrt(A),0)*1.001
need('bound for the planes beyond L2 is above their sum at L2',bool(np.all(S-I>=faces(L2)))); use(S,'>%d'%L2)
for i,T in enumerate(TS): print(f'T={T}: n_0 >= {worst[i]:.5f} for every even L>=6, worst at L={at[i]}, slope >= {slope[i]:.3f}')
need('the table of the paper, and slopes > 0',bool(np.all(worst>=TABLE) and np.all(slope>0)))
X=exact(L1+2)[:nT]; need('exact sum at L=%d below integral + planes'%(L1+2),bool(np.all(X<=(I+faces(L1+2))[:nT])))
Y=exact(1000)[:nT]; need('control, must fail: 0.98 x integral as a bound at L=1000: short by '+str((Y-.98*I[:nT]).round(5)),bool(np.all(Y>.98*I[:nT])))
need('control, must fail: .020 at T=.6 with these tools',worst[-1]<.020)
T=.9; e=1/8-T*math.log(2)/12; TS=[T]*nT; e0=[e]*nT; v=2*(e-exact(100)[0]); need(f'control, must fail: T=.9 gives no order (bound {v:.4f})',v<0)
print('failures',bad,'peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20); sys.exit(bad>0)
