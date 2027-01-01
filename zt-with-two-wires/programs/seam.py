"""What the usual four-probe values show. A bar 10 x 5 with an edge piece (x from 2 to 8, depth 1.5) behind a seam; heat and current through the full end faces;
probes for voltage and temperature on the upper edge at x = 3.5 and 6.5. Then 300 random patchworks. Finite volumes, both fields coupled."""
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl, resource, sys
def bar(s,S,k,h,lx=10,ly=5):
    """cell arrays (nx,ny) of conductivity, Seebeck coefficient, heat conductivity (T = 1); returns usual zT, two-wire zT, through end faces"""
    nx,ny=s.shape; N=nx*ny; id=np.arange(N).reshape(nx,ny); r=[];c=[];v=[]; rho=1/s
    def add(p,q,g,A,B):                                            # bond with matrix (g, A, B) = (gV, gVT, gTT) between cell p and q (q<0: boundary node, value given)
        for (o,w) in ((0,g),(1,A),(2,A),(3,B)):
            i,j=(o//2)*N,(o%2)*N; r.extend([p+i,q+i,p+i,q+i]); c.extend([p+j,q+j,q+j,p+j]); v.extend([w,w,-w,-w])
    def bond(a,b):                                                  # two half cells in series: resistances and voltages add
        (s1,S1,k1),(s2,S2,k2)=a,b; W=.5/k1+.5/k2; K=1/W; Sm=(S1*.5/k1+S2*.5/k2)/W; R=.5/s1+.5/s2+(.5*S1*S1/k1+.5*S2*S2/k2)-Sm*Sm*W; g=1/R
        return g,g*Sm,g*Sm*Sm+K                                     # T = 1, zero current in the series element fixes Sm
    F=(s,S,k); g=lambda A,B:bond([f[A] for f in F],[f[B] for f in F])
    a,b=np.s_[:-1,:],np.s_[1:,:]; add(id[a].ravel(),id[b].ravel(),*[x.ravel() for x in g(a,b)])
    a,b=np.s_[:,:-1],np.s_[:,1:]; add(id[a].ravel(),id[b].ravel(),*[x.ravel() for x in g(a,b)])
    r,c,v=[np.concatenate([np.ravel(x) for x in y]) for y in (r,c,v)]; A=sp.csc_matrix((v,(r,c)),shape=(2*N,2*N)).tolil()
    L,Rr=id[0],id[-1]; rhs=np.zeros((2*N,4))                         # columns: V left = 1, V right = 1, T left = 1, T right = 1
    AA=sp.csc_matrix((v,(r,c)),shape=(2*N,2*N)); dr=[];dc=[];dv=[]; con={}
    for t,(cells,line) in enumerate(((L,0),(Rr,-1))):
        gg=2*s[line]; B=gg*S[line]; C=gg*S[line]**2+2*k[line]; con[t]=(cells,gg,B,C)
        for (i,j,w) in ((0,0,gg),(0,N,B),(N,0,B),(N,N,C)): dr.append(cells+i); dc.append(cells+j); dv.append(w)
        rhs[cells,t]=gg; rhs[cells+N,t]=B; rhs[cells,2+t]=B; rhs[cells+N,2+t]=C
    AA=(AA+sp.csc_matrix((np.concatenate(dv),(np.concatenate(dr),np.concatenate(dc))),shape=(2*N,2*N))).tocsc(); x=sl.splu(AA).solve(rhs)
    def flow(t,y,Vc,Tc): cells,gg,B,C=con[t]; dV=Vc-y[cells]; dT=Tc-y[cells+N]; return (gg*dV+B*dT).sum(),(B*dV+C*dT).sum()
    Y=np.zeros((4,4))                                                # terminal matrix: unknown (V0,V1,T0,T1) -> flows (J0,J1,j0,j1)
    for q in range(4): u=np.eye(4)[q]; f0=flow(0,x[:,q],u[0],u[2]); f1=flow(1,x[:,q],u[1],u[3]); Y[:,q]=[f0[0],f1[0],f0[1],f1[1]]
    G,M,H=Y[0,0],Y[0,2],Y[2,2]                                      # J = G V + M T, j = M V + H T between the faces
    Voc=-M/G; P=M*Voc+H; z2=Voc**2/(P*(1/G0(s,h)))                   # dT = 1; fast resistance = 1/G0
    st=lambda VV,TT:x[:,0]*VV+x[:,2]*TT
    w=max(1,int(round(.5/h))); pr=lambda y,x0:y[id[int(round((x0-.25)/h)):int(round((x0-.25)/h))+w,-1]].mean()
    y=st(Voc,1.); t4=pr(y[N:],3.5)-pr(y[N:],6.5); v4=pr(y[:N],3.5)-pr(y[:N],6.5); f=x0(s); r4=pr(f,3.5)-pr(f,6.5); J=G0(s,h)
    return dict(four=(v4/t4)**2*(t4/P)/(r4/J),two=z2,S4=-v4/t4,rho4=r4/J*ly/3,kap4=P*3/ly/t4)
_c={}
def x0(s):                                                           # fast state: potential for V left = 1, right = 0, temperature uniform
    nx,ny=s.shape; N=nx*ny; id=np.arange(N).reshape(nx,ny); w=lambda a,b:2*s[a]*s[b]/(s[a]+s[b]); R=[];C=[];V=[]
    for a,b in ((np.s_[:-1,:],np.s_[1:,:]),(np.s_[:,:-1],np.s_[:,1:])):
        p,q,g=id[a].ravel(),id[b].ravel(),w(a,b).ravel(); R+=[p,q,p,q]; C+=[p,q,q,p]; V+=[g,g,-g,-g]
    R+=[id[0],id[-1]]; C+=[id[0],id[-1]]; V+=[2*s[0],2*s[-1]]; A=sp.csc_matrix((np.concatenate(V),(np.concatenate(R),np.concatenate(C)))); b=np.zeros(N); b[id[0]]=2*s[0]; y=sl.spsolve(A,b); _c['G']=(2*s[0]*(1-y[id[0]])).sum(); _c['k']=s.tobytes(); return y
def G0(s,h):
    if _c.get('k')!=s.tobytes(): x0(s)
    return _c['G']
def seam(c,m,width,ke):
    h=1/m; X=(np.arange(10*m)+.5)*h; Y=(np.arange(5*m)+.5)*h; X,Y=np.meshgrid(X,Y,indexing='ij'); ins=(X>2)&(X<8)&(Y>3.5); out=(X>2-width)&(X<8+width)&(Y>3.5-width)&~ins
    s=np.where(out,c,1.); return bar(s,np.ones_like(s),np.where(out,1-ke+ke*c,1.),h)
if __name__=='__main__':
    print('local zT = 1 in the good parts, lower in the seam. Seam: conductivity c, heat conductivity 1 or .7+.3c'); good=True
    for width in (.5,1.):
        for ke in (0,.3):
            for c in (1,.3,.1,.03,.01,.001):
                o=[seam(c,m,width,ke) for m in (4,8)]; good&=max(q['two'] for q in o)<=1+1e-9
                print('seam width %.1f  kappa share %.1f  c %-5g usual %.3f %.3f   two-wire %.3f %.3f'%(width,ke,c,o[0]['four'],o[1]['four'],o[0]['two'],o[1]['two']))
                if c==.001: high=o[1]['four']
    rng=np.random.default_rng(1)
    for name,sg,ds in (('moderate',np.log(1.5),.1),('strong',np.log(4),.3)):
        q=[]
        for r in range(300):
            s=np.exp(rng.normal(0,sg,(10,5))); S=1+rng.uniform(-ds,ds,(10,5)); k=.7+.3*s; z=S*S*s/k; up=lambda a:np.kron(a,np.ones((3,3))); o=bar(up(s),up(S),up(k),1/3); q.append((o['four'],o['two'],z.max(),np.median(z)))
        q=np.array(q); good&=(q[:,1]<=q[:,2]+1e-9).all(); f=q[:,0]/q[:,1]
        print('%s patchwork (300 bars): usual above the best place %d, two-wire above the best place %d; usual/two-wire 5,50,95 per cent: %.2f %.2f %.2f, largest %.2f; usual above two-wire in %d'%(name,(q[:,0]>q[:,2]).sum(),(q[:,1]>q[:,2]+1e-9).sum(),*np.percentile(f,[5,50,95]),f.max(),(f>1).sum()))
    print('peak MB %d'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20)); print('seam.py','PASSED' if good and high>1 else 'FAILED')
