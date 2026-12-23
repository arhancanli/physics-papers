"""Floating point, no part of any proof: tries to find planar states below certificates of the second kind, with mean value zero and with free mean value and the multiplier of the certificate.
Starts: layers, hexagonal cylinders, both side by side in cells of 6 to 20 periods, strained hexagonal supercells, random.  usage: search_planar_gyroid.py [SEED [RUNS]]"""
import sys,os,json,time;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from fractions import Fraction as Fr
from states import State,coords
D=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates-2.json')))['certificates'];bad=0;rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 2);nr=int(sys.argv[2]) if len(sys.argv)>2 else 24;q3=np.sqrt(3)/2
def grid(B,K):   # indices with |B h|<=K : h_i <= K |a_i|/2pi
    A=np.linalg.inv(B);hm=[int(np.floor(K*np.linalg.norm(A[i]))) for i in range(2)];N=[4*h+2 for h in hm];N=[n+(n%2) for n in N];return N,hm
for n in (('4','-11/5'),('3','-47/20'),('7/2','-9/5'),('9/2','-91/40'),('5','-13/5')):
    d=next(C for C in D if (C['kappa'],C['t'])==n);kap,t,mu,c=[float(Fr(d[x])) for x in ('kappa','t','mu','c')];R=[];pr=[]
    def go(B,K,f,mm,lab):
        N,hm=grid(B,K);s=State(kap,t,B,N,K,hm,mu if mm else None);X=coords(N,B);v=f(X)
        if not mm: v=v-v.mean()
        e,z=s.solve(s.start(v));R.append((e,mm,lab,s.pairs,s.fields(z)[1],z[:3]));pr.append(s.pairs);return e,s,z
    hexB=np.array([[1,0],[.5,q3]]);hexf=lambda X,a=1.2,m=0:m+a*(np.cos(X[0])+2*np.cos(X[0]/2)*np.cos(q3*X[1]))*.9
    lamB=np.array([[1,0],[0,1.]])
    # pure phases, 1 period, cut-off 6
    ph={}
    for mm in (0,1):
        ph['hex',mm]=min(go(np.array([[q3,0],[.5,1.]]),6.,lambda X:-.2*mm+a*(np.cos(X[1])+2*np.cos(X[1]/2)*np.cos(q3*X[0])),mm,'hex')[0] for a in (1.1,.8,1.5,-1.1))
        ph['layers',mm]=go(np.array([[1,0],[0,1.]]),6.,lambda X:2.5*np.cos(X[0]),mm,'layers')[0]
    mix=[]
    for n1 in (6,10,14,18,20):
        for fr in (.3,.5,.7):
            B=np.array([[1/n1,0],[0,q3]]);L=2*np.pi*n1
            f=lambda X:np.where(X[0]<fr*L,.35+2.4*np.cos(X[0]),-.16+1.1*(np.cos(X[0])+2*np.cos(X[0]/2)*np.cos(q3*X[1])))
            for mm in (0,1): mix.append((n1,fr,mm,go(B,2.7,f,mm,'mix%d_%.1f'%(n1,fr))[0]))
    HB=np.array([[q3,0],[.5,1.]])
    for j in range(16):     # hexagonal supercells with noise and strain: other cylinder patterns
        P=[(2,1),(2,2),(3,2),(3,3)][j%4];B=np.array([HB[:,0]/P[0],HB[:,1]/P[1]]).T;B=B@np.eye(2);K=4.5 if P[0]*P[1]<=4 else 3.2
        if abs(B[0,1])>1e-12: raise SystemExit
        N,hm=grid(B,K);r=rng.normal(size=N)*rng.uniform(.2,2.);go(B,K,lambda X:-.2*(j//4%2)+1.1*(np.cos(X[1])+2*np.cos(X[1]/2)*np.cos(q3*X[0]))+r,j//4%2,'hexsuper')
    for j in range(nr):
        area=rng.uniform(1.,23.);asp=np.exp(rng.uniform(-1.2,1.2));g0=np.sqrt(asp/area);g2=1/area/g0;B=np.array([[g0,0],[rng.uniform(-.5,.5)*g2,g2]]);K=min(2.7*np.sqrt(23/area),4.5);amp=rng.uniform(.3,3);off=rng.uniform(-.4,.4)
        N,hm=grid(B,K);r=rng.normal(size=N)*amp+off;e,s,z=go(B,K,lambda X:r,j%2,'random')
        if j==0: gt=s.gradtest(z+1e-2*rng.normal(size=z.size),rng)
    for mm,txt in ((0,'mean zero'),(1,'free mean')):
        bad+=sum(r[0]<c for r in R if r[1]==mm)
        S=sorted((r for r in R if r[1]==mm),key=lambda r:r[0]);print('kappa %.4g t %.4g'%(kap,t),txt,'c %.5f'%c,'lowest %.5f'%S[0][0],S[0][2],'mean %.3f'%S[0][4],'excess %.5f'%(S[0][0]-c),'pure hex %.5f layers %.5f'%(ph['hex',mm],ph['layers',mm]),'best random %.5f hexsuper %.5f'%tuple(min(r[0] for r in S if r[2]==q) for q in ('random','hexsuper')),'mix by length',{k:round(float(min(e for a,_,x,e in mix if a==k and x==mm)),4) for k in (6,10,14,18,20)},'below the bound',sum(r[0]<c for r in S),'of',len(S),flush=True)
    print('   pairs of modes min/median/max',min(pr),int(np.median(pr)),max(pr),'gradient test %.6f %.6f'%gt,flush=True)
print('RESULT search_planar_gyroid, no planar state below a bound','OK' if not bad else 'FAIL')
