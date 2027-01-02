"""Floating-point test of the tables in bounds.py, no part of the proof: at random points z and random kappa <= kappa_0 the exact coefficients of (a*-conj z)^m
of every operator are compared with the bounds of Section 9.1, and so are the energies, the component along |0> that the free motion leaves, the crossing part
of a circle and the columns of the exact matrices on the number states 0..19. All quotients exact/bound must be at most 1."""
import os,sys,math,random,resource,numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import bounds as B
random.seed(3); pt=B.POINTS['I']; nm=B.Norm(pt['lam'],pt['om'],pt['G']); worst={}; miss=0; cnt=0
R=np.geomspace(.93*nm.r1,20.,151); ps=np.linspace(0,math.pi/2,41); 
Rl=np.repeat(R[:-1],40); pl=np.tile(ps[:-1],150)
def der(f,m,t,eps): # m-th derivative of eps*sin, eps*cos
    q=m%4; s,c=math.sin(t),math.cos(t); return eps*((s,c,-s,-c)[q] if f=='s' else (c,-s,-c,s)[q])
for it in range(6000):
    lam=18*random.choice([1,1,1.3,4,30]); k=(2*lam)**-.5; eps=math.exp(-k*k/2); xm=math.pi/2/k
    x=random.uniform(0,min(xm,19)) if random.random()<.7 else random.uniform(.9*min(xm,19),min(xm,19)); y=random.choice([random.uniform(0,3),random.uniform(0,19)]); z=x+1j*y
    if abs(z)<=2.3: continue
    u=math.sin(k*x)/k; r=math.hypot(u,y)
    if r>=20: continue
    t=2*k*x; M=28; fac=math.factorial
    S=[k**(m-1)/fac(m)*der('s',m,t,eps) if m else der('s',0,t,eps)/k for m in range(M)]
    Rr=[-k**(m-1)/fac(m)*der('c',m,t,eps) if m else (eps-der('c',0,t,eps))/k for m in range(M)]
    C=[k**m/fac(m)*der('c',m,t,eps) for m in range(M)]
    V1=[0,0]+[k**m/fac(m)*(-lam*der('c',m,t,eps)-(lam if m==2 else 0)) for m in range(2,M)]
    mul=lambda c:[(2j*y*c[m] if m<len(c) else 0)+((m+1)*c[m+1] if m+1<len(c) else 0)-(c[m-1] if m else 0) for m in range(len(c)+1)]
    V3=mul(S); V3[0]-=eps; YC=mul(C); V4=mul(YC); V4[0]+=1
    ex={'X':[2*x,1],'Y':[2j*y,-1],'S':S,'R':Rr,'C':C,'YC':YC,'V1':V1,'V2':[4*x*x,4*x,1],'V3':V3,'V4':V4}
    # boxes that contain the point
    i=np.searchsorted(R,r)-1; j=min(39,int(math.atan2(y,u)/(math.pi/2)*40)); uh=B.fup(R[i+1]*np.cos(ps[j])); yh=B.fup(R[i+1]*np.sin(ps[j+1])); idx=np.nonzero((nm.u==uh)&(nm.y==yh)&~nm.far)[0]
    if len(idx)==0: miss+=1; continue
    b=idx[0]; cnt+=1
    assert nm.En[b]<=eps*u*u+y*y+1e-12 and nm.x[b]>=x-1e-12
    Lp=lam*(t-eps*math.sin(t)); L=lam*(t*t/2-eps*(1-math.cos(t))); lk=abs(k*z.conjugate()*Lp-L)*math.exp(-abs(z)**2/2); worst['leak']=max(worst.get('leak',0),lk/nm.leak.v[b])
    for o,c in ex.items():
        for m in range(min(len(c),24)):
            q=nm.D[o][m].v[b] if m<len(nm.D[o]) else 0; v=abs(c[m])
            if v>1e-25: worst[o]=max(worst.get(o,0),v/q if q>0 else 9e9)
    d=(math.pi/2/k-x); 
    for m in (1,2,4,8): 
        fr=math.acos(min(1,d/math.sqrt(m)))/math.pi; p=nm.part(math.sqrt(m))[b]; assert p>=fr-1e-12,(m,p,fr)
print('points',cnt,'outside the boxes',miss,'largest exact/bound (must be <= 1):',{a:round(float(v),4) for a,v in worst.items()})
# number states
k=nm.k0; N=150; a=np.diag(np.sqrt(np.arange(1,N)),1).astype(complex); ad=a.T; X=a+ad; Y=a-ad; w,U=np.linalg.eigh(X); f=lambda g:(U*g(k*w))@U.conj().T; I=np.eye(N); eps=math.exp(-k*k/2); lam=1/(2*k*k)
S=f(np.sin)/k; C=f(np.cos); Rm=(eps*I-C)/k; c0=lambda A:A-A[0,0]*I
E={'X':X,'Y':Y,'S':S,'R':Rm,'C':C,'YC':Y@C,'V1':c0(lam*(I-C)-.25*X@X),'V2':X@X-I,'V3':c0(Y@S),'V4':Y@Y@C+I}
wt=np.array([1.]+[nm.wt(j) for j in range(1,N)]); res={}
for o,A in E.items():
    T,Z=nm.number(o); col=[(np.abs(A[1:100,q])@wt[1:100])/wt[q] for q in range(20)]; z=[abs(A[0,q])/wt[q] for q in range(20)]
    res[o]=(round(float(max(c/max(t,1e-300) for c,t in zip(col,T))),4),round(float(max((c-t) for c,t in zip(z,Z))),4))
print('number states, largest exact/bound, largest excess of the vacuum part:',res)
ok=miss==0 and max(worst.values())<=1+1e-9 and all(a<=1+1e-9 and b<=1e-9 for a,b in res.values())
half={o:res[o][0]*2 for o in res}; print('  CONTROL bounds divided by 2','PASSED (WRONG)' if max(half.values())<=1 else 'refused, as it must be')
print('RESULT:','all passed' if ok else 'FAILED'); print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); sys.exit(0 if ok else 1)
