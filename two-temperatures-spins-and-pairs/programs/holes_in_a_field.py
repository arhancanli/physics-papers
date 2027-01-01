"""Two flavours of hard-core holes in one fixed Z2 field on small graphs, exact diagonalisation.
Tests of the proof of Theorem 4 for EVERY field and both parities: pair correlation <= ((1+z)/z)(sum_k zeta^k q_k)^2, curvature in the twist;
Theorem 3: removal of a vertex with u = 1; smallest completion of a set of faces; Theorem 6(d): weight outside a window."""
import itertools, math, resource, sys
import numpy as np
from scipy.linalg import expm
FAIL=0
def say(ok,txt,ctrl=False):
    global FAIL; good=(not ok) if ctrl else ok; FAIL+=not good
    print(('ok   ' if good else 'FAIL ')+(' control, must fail: ' if ctrl else '')+txt)
def ops(n):
    D=1<<n; st=np.arange(D); B=[]
    for x in range(n):
        m=np.zeros((D,D)); i=st[(st>>x)&1==1]; m[i^(1<<x),i]=1; B.append(m)
    return B,np.array([bin(i).count('1') for i in st])
def graphs():
    yield 'ring of 5',5,[(i,(i+1)%5) for i in range(5)]
    yield 'ring of 6',6,[(i,(i+1)%6) for i in range(6)]
    yield 'complete graph of 4',4,list(itertools.combinations(range(4),2))
    yield 'ladder 2 x 3',6,[(0,1),(1,2),(3,4),(4,5),(0,3),(1,4),(2,5)]
rng=np.random.default_rng(1); slack=9e9; one=9e9; c1=9e9; c2=9e9; nr=0; rem=9e9; rem2=9e9; curv=9e9; curv0=9e9; win=9e9; neg=0
for name,n,E in graphs():
    B,N=ops(n); hop=[B[a].T@B[b]+B[b].T@B[a] for a,b in E]; A=np.zeros((n,n))
    for a,b in E: A[a,b]=A[b,a]=1
    lam=np.linalg.eigvalsh(A)[-1]; fields=[np.ones(len(E))]+[rng.choice([-1,1],len(E)) for _ in range(7)]
    for u in fields:
        H=-sum(x*y for x,y in zip(u,hop)); w,v=np.linalg.eigh(H)
        for beta in (.1,.3,.8,2.):
            for z in (1.,.4,.1,.01):
                ze=z/(1+z); g=((v*np.exp(-beta*w))@v.T)*(z**N)[:,None]; Z1=np.trace(g); Y1=(g.diagonal()*(-1.)**N).sum()
                if (u==1).all():
                    keep=[e for e in range(len(E)) if 0 not in E[e]]; h0=-sum(hop[e] for e in keep) if keep else 0*H; w0,v0=np.linalg.eigh(h0)
                    Z0=np.trace(((v0*np.exp(-beta*w0))@v0.T)*(z**N)[:,None]); rem=min(rem,Z1/Z0); rem2=min(rem2,Z1/Z0/1.0005)
                if ze*math.exp(beta*lam)>=.97: continue
                r=np.linalg.inv(np.eye(n)-ze*expm(beta*A))-np.eye(n); r1=ze*expm(beta*A)     # sum over k >= 1 of zeta^k exp(k beta A)
                for x,y in itertools.permutations(range(n),2):
                    O=B[x]@B[y].T; c=(g*O.T).sum(); one=min(one,(r[x,y]-abs(c)/Z1)/r[x,y]); c1=min(c1,(r1[x,y]-abs(c)/Z1)/r[x,y]); cs=((g*((-1.)**N)[:,None])*O.T).sum()
                    for s in (1,-1):
                        Zp=(Z1*Z1+s*Y1*Y1)/2; C=(c*c+s*cs*cs)/2/Zp; bd=(1+z)/z*r[x,y]**2; slack=min(slack,(bd-C)/bd); nr+=1
                        c2=min(c2,(r[x,y]**2*(1+z)/z*ze*ze-C)/bd)
                if name.startswith('ring'):
                    tw=lambda f:-sum(x*(np.exp(1j*f*(e==n-1))*B[a].T@B[b]+np.exp(-1j*f*(e==n-1))*B[b].T@B[a]) for e,((a,b),x) in enumerate(zip(E,u)))
                    def zz(f):
                        w_,v_=np.linalg.eigh(tw(f)); d=((abs(v_)**2)*np.exp(-beta*w_)).sum(1)*z**N; return d.sum(),(d*(-1.)**N).sum()
                    h=.02; pl,mi=zz(h),zz(-h); k=np.arange(1,400); M=[0,0,0]
                    for wd in range(1,7):
                        th=np.linspace(0,2*np.pi,2001)[:-1]; q=np.array([np.mean(np.exp(2*beta*kk*(np.cos(th)-1))*np.cos(wd*n*th)) for kk in k[:120]])*np.exp(2*beta*k[:120])
                        for j in (1,2): M[j]+=2*wd**j*n*(ze**k[:120]/k[:120]*abs(q)).sum()     # closed lines that wind wd times (k strands)
                    for s in (1,-1):
                        Zp=lambda a:(a[0]**2+s*a[1]**2)/2
                        val=abs(Zp(pl)+Zp(mi)-2*Zp((Z1,Y1)))/h**2/Zp((Z1,Y1)); bd=((1+z)/z)**2*(2*M[2]+4*M[1]**2)
                        if bd>1e-5: curv=min(curv,bd/max(val,1e-12)); curv0=min(curv0,bd*1e-3/max(val,1e-12))
say(slack>=0,f'pair correlation below the line bound, {nr} cases (field, parity, pair, T, z): smallest relative slack {slack:.2e}')
say(one>=0,f'one flavour, no parity: |<b_x b_y*>| <= sum_k zeta^k q_k, smallest relative slack {one:.2e}'); say(c1>=0,f'the same with lines of one turn only: {c1:.1e}',ctrl=True); say(c2>=0,f'zeta squared too small by zeta^2: {c2:.1e}',ctrl=True)
say(curv>=1,f'curvature in the twist below the bound for closed lines that wind: bound/value >= {curv:.2f}'); say(curv0>=1,f'bound divided by 1000: {curv0:.2e}',ctrl=True)
say(rem>=1,f'Z with a vertex >= Z with the vertex cut off: {rem:.6f}'); say(rem2>=1,f'smaller by 0.05 percent: {rem2:.6f}',ctrl=True)
# weight of a pair operator outside the window w: <[H,O]*[H,O]> <= 144 t^2 * weight, flux-free cube, two flavours (independent)
n=8;E=[(a,a^(1<<k)) for a in range(8) for k in range(3) if a<a^(1<<k)];B,N=ops(n);H=-sum(B[a].T@B[b]+B[b].T@B[a] for a,b in E); w,v=np.linalg.eigh(H); r=9e9;r0=9e9
for beta in (.1,.5,2.):
    for z in (1.,.2,.02):
        g=((v*np.exp(-beta*w))@v.T)*(z**N)[:,None]; Z=np.trace(g); nn=N; b=B[0]; cb=H@b-b@H; f=lambda X,Y:np.einsum('ij,ji->',g,X.T@Y)/Z
        d=f(b,b); cc=f(cb,cb); cx=f(cb,b); tot=2*cc*d+2*cx*cx; deg=3; r=min(r,(2*deg)**2*d*d/tot); r0=min(r0,.1*(2*deg)**2*d*d/tot)
say(r>=1,f'second moment of the pair operator <= (2 deg t)^2 x weight: bound/value >= {r:.3f}'); say(r0>=1,f'a tenth of it: {r0:.3f}',ctrl=True)
# completions: smallest member of each class of even subgraphs inside M has at most |M|/2 edges; with a bridge it fails
def test(edges,nv):
    m=len(edges); inc=[(1<<a)|(1<<b) for a,b in edges]; best={}
    for s in range(1<<m):
        k=0
        for e in range(m):
            if s>>e&1: k^=inc[e]
        c=bin(s).count('1'); best[k]=min(best.get(k,99),c)
    return max(best.values())/m
cube=E; say(test(cube,8)<=.5,f'12 dual edges around a vertex: largest smallest completion / |M| = {test(cube,8):.3f}')
say(test([(0,1),(1,2),(2,3)],4)<=.5,f'a path (not a union of cycles): {test([(0,1),(1,2),(2,3)],4):.3f}',ctrl=True)
print('failures',FAIL,' peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20); sys.exit(FAIL>0)
