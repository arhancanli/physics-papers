"""Floating point, no part of any proof: three-dimensional competitors of the double gyroid. Energies e_X(m) at fixed mean values m, with a free cell (six parameters), and the lower convex hull at total mean value zero (mixtures of two states).
Then a tangent test at 12 points: is a mixture of the gyroid with layers or cylinders lower than the gyroid alone?  usage: three_dimensional.py"""
import sys,os;sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from itertools import permutations,product
from states import State,coords
c,s=np.cos,np.sin
def star(h,X):   # all sign changes and permutations
    S={tuple(a*b for a,b in zip(p,sg)) for p in permutations(h) for sg in product((1,-1),repeat=3)};return sum(c(k[0]*X[0]+k[1]*X[1]+k[2]*X[2]) for k in S)/2
gy=lambda X:s(X[0])*c(X[1])+s(X[1])*c(X[2])+s(X[2])*c(X[0])
di=lambda X:c(X[0])*c(X[1])*c(X[2])-s(X[0])*s(X[1])*s(X[2])
def fddd(X,sg):   # seed waves (111),(022),(004) averaged over Fddd (No. 70, origin at the inversion centre)
    x=[a/2/np.pi for a in X];q=.25;h=.75;o=0
    for S,w in (((1,1,1),(0,0,0)),((-1,-1,1),(h,h,0)),((-1,1,-1),(h,0,h)),((1,-1,-1),(0,h,h))):
        for i in (1,-1):
            y=[i*(S[j]*x[j]+w[j])*2*np.pi for j in range(3)];o=o+1.0*c(y[0]+y[1]+y[2])+sg[0]*1.*c(2*y[1]+2*y[2])+sg[1]*.5*c(4*y[2])
    return o*.5
q3=np.sqrt(3);I=np.eye(3);cub=lambda n2:I/np.sqrt(n2)
phases={ # name: (cell matrix with |k| near 1, start field in lattice phases)
 'gyroid':(cub(6.3),lambda X:3.6*(gy(X)**2-.75)),'gyroid-':(cub(6.3),lambda X:-3.6*(gy(X)**2-.75)),
 'bcc':(cub(2),lambda X:.5*star((1,1,0),X)),'fcc':(cub(3.2),lambda X:.6*(star((1,1,1),X)+.5*star((2,0,0),X))),
 'DD':(cub(2.2),lambda X:4*(di(X)**2-.25)),'P2':(cub(3),lambda X:.7*(c(X[0])+c(X[1])+c(X[2]))**2-1),
 'A15':(cub(5),lambda X:.35*(star((2,1,0),X)+star((2,0,0),X)+.8*star((2,1,1),X))),
 **{'Fddd%d'%i:(np.diag([q3/2,q3/4,1/4.]),(lambda sg:lambda X:fddd(X,sg))(sg)) for i,sg in enumerate(((1,1),(1,-1),(-1,1),(-1,-1)))},
 'HPL':(np.array([[1/3.,0,0],[0,q3/2,0],[0,.5,1.]])*1.0,lambda X:2.2*c(3*X[0])+.5*c(3*X[0])*(c(X[1])+c(X[2])+c(X[1]-X[2]))+.4*s(X[0])*c(X[1])),
 'cylinders':(np.array([[1.,0,0],[.5,q3/2,0],[0,0,.7]]),lambda X:1.1*(c(X[0])+c(X[1])+c(X[0]-X[1]))),
 'layers':(I,lambda X:2.5*c(X[0]))}
def run(kap,t,ms,names,N0=24):
    E={}
    for nm in names:
        B,f=phases[nm];N=((32,)*3 if nm=='gyroid' else (N0,)*3) if nm not in('layers','cylinders') else ((40,8,8) if nm=='layers' else (28,28,4));hm=None if nm not in ('layers','cylinders') else ((9,0,0) if nm=='layers' else (6,6,0))
        z=None;g=np.array(np.meshgrid(*[2*np.pi*np.arange(n)/n for n in N],indexing='ij'));X=g;E[nm]=[]
        for m in ms:
            S=State(kap,t,B,N,9.,hm,None,m)
            z0=S.start(m+f(X)-f(X).mean()) if z is None else z
            e,zz=S.solve(z0,700 if z is None else 120,1e-6);E[nm].append(e);z=zz
            if nm not in S.__dict__ and m==ms[0]: v=S.fields(zz)[3];E[nm+'_cell']=S.fields(zz)[0]
    return E
def hull(ms,cur):
    pts=[(m,e,n) for n,es in cur.items() for m,e in zip(ms,es)];b=(9,)
    for m1,e1,a in pts:
        for m2,e2,d in pts:
            if m1<=0<=m2: y=e1 if m1==m2 else (e1*m2-e2*m1)/(m2-m1);b=min(b,(y,a,m1,d,m2)) if m1!=m2 or a==d else b
    return tuple(x if isinstance(x,str) else round(float(x),5) for x in b)
if __name__=='__main__':
    pts=[(4,-2.15),(3,-2.35),(3.5,-1.8),(4.5,-2.275),(5,-2.6)];names=['gyroid','bcc','fcc','DD','Fddd2','HPL','cylinders','layers']
    for kap,t in pts:
        up=np.round(np.arange(0,.61,.1),2);dn=np.round(np.arange(0,-.61,-.1),2);A=run(kap,t,up,names);Bq=run(kap,t,dn[1:],names);ms=list(dn[1:][::-1])+list(up);cur={n:list(Bq[n][::-1])+list(A[n]) for n in names}
        i0=ms.index(0.);z={n:round(float(cur[n][i0]),5) for n in names};print('kappa %g t %g, mean value zero:'%(kap,t),', '.join('%s %.5f'%x for x in sorted(z.items(),key=lambda x:x[1])),flush=True)
        f=lambda b:'%.5f (%s with mean %.1f, %s with mean %.1f)'%b if b[2]!=b[4] else '%.5f (%s alone)'%(b[0],b[3] if b[4]==0 else b[1])
        G={n:cur[n] for n in ('gyroid','cylinders','layers')};print('   lowest mixture of cylinders and layers',f(hull(ms,{n:cur[n] for n in ('layers','cylinders')})),'| with the gyroid',f(hull(ms,G)),flush=True)
        if kap==3.5:
            rng=np.random.default_rng(3);R=[]
            for j in range(12):
                L=rng.uniform(1.2,2.8);B=np.diag(np.exp(rng.uniform(-.2,.2,3)))/L;S=State(kap,t,B,(24,)*3,9.);v=rng.normal(size=(24,)*3)*rng.uniform(.5,3);e,zz=S.solve(S.start(v),500,1e-6);R.append(round(float(e),5))
            print('   12 random three-dimensional starts, lowest',min(R),flush=True)
    for kap,lo,hi in ((3,-2.35,-1.75),(4,-2.55,-1.85),(5,-2.6,-2.)):
        for t in np.linspace(lo,hi,4):   # e_X(m) - e_G(0) - e_G'(0) m, smallest value over m; negative: a mixture of the gyroid with X is lower than the gyroid
            g=run(kap,t,[0.,.1],['gyroid'])['gyroid'];sl=(g[1]-run(kap,t,[-.1],['gyroid'])['gyroid'][0])/.2;P=[.2,.3,.4,.5,.6];L=run(kap,t,P,['layers'])['layers'];Mn=[-.1,-.15,-.2,-.3,-.4,-.5];H=run(kap,t,Mn,['cylinders'])['cylinders']
            dl=min(e-g[0]-sl*m for e,m in zip(L,P));dh=min(e-g[0]-sl*m for e,m in zip(H,Mn));print('tangent test, kappa %g t %.3f: gyroid %.5f, layers %.4f, cylinders %.4f: %s'%(kap,t,g[0],dl,dh,'the gyroid alone' if min(dl,dh)>0 else 'a mixture with '+('layers' if dl<0 else 'cylinders')+' is lower'),flush=True)
    print('RESULT three_dimensional done OK')
