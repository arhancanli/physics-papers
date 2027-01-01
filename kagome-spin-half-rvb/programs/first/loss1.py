"""Lower bound of f for ANY patch (set of faces) and ANY set of cut lines: extremes of Z(M+w)/Z(M) over PRODUCT outer vectors (floating point, own tensors).
Also D = 1 only: use it to COMPARE patches. usage: loss1.py NAME ...   (see SH); env R (weight of the cut), RS restarts"""
import os,sys,time,resource,threading
for v in ('OMP_NUM_THREADS','VECLIB_MAXIMUM_THREADS','OPENBLAS_NUM_THREADS'): os.environ.setdefault(v,'1')
import numpy as np, scipy.linalg as sl
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from geo import *
def dog():
    while True:
        r=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
        if r>float(os.environ.get('MB','290')): print('MEMORY LIMIT %.0f'%r,flush=True); os._exit(3)
        time.sleep(.05)
threading.Thread(target=dog,daemon=True).start()
eps=np.array([[0,1.],[-1,0]])/np.sqrt(2)
t3=np.zeros((3,3,3)); t3[0,0,0]=1; t3[1:,1:,0]=eps; t3[0,1:,1:]=eps; t3[1:,0,1:]=eps.T      # edges anticlockwise 0,1,2; singlets i -> i+1
g=np.zeros((2,3,3)); g[0,1,0]=g[0,0,1]=1; g[1,2,0]=g[1,0,2]=1
B=np.einsum('sxy,suv->xuyv',g,g).reshape(9,9); T2=np.einsum('abc,def->adbecf',t3,t3).reshape(9,9,9)
_pick=[(0,0),(1,1),(0,1),(0,2),(1,0),(2,0)]; _full=np.einsum('sxy,suv->xuyv',g,g); LEG6=np.stack([_full[:,:,y,z].reshape(9) for y,z in _pick],1); SEL6=np.zeros((6,9))
for _c,_l in enumerate([[(0,0)],[(1,1),(2,2)],[(0,1)],[(0,2)],[(1,0)],[(2,0)]]):
    for y,z in _l: SEL6[_c,3*y+z]=1.
assert np.allclose(LEG6@SEL6,B)          # a bond has rank 6
def cartesian(p): return (p[0]+p[1]/2,p[1]*.75**.5)
def ordered(t):            # edges of a triangle anticlockwise
    c=[sum(cartesian(p)[i] for p in t)/3 for i in (0,1)]; ps=sorted(t,key=lambda p:np.arctan2(cartesian(p)[1]-c[1],cartesian(p)[0]-c[0])); return [frozenset((ps[i],ps[(i+1)%3])) for i in range(3)]
class Net:
    def __init__(s,P,cut,w,r):
        T=TR(P); own={}
        for t in T:
            for e in ordered(t): own.setdefault(e,[]).append(t)
        inn={e for e in own if len(own[e])==2}; cut={e for e in cut if e in inn}; s.w=w; assert w in inn and w not in cut
        # component of w
        st=[own[w][0]]; C=set(st)
        while st:
            t=st.pop()
            for e in ordered(t):
                if e in inn and e not in cut:
                    for u in own[e]:
                        if u not in C: C.add(u); st.append(u)
        s.tri=sorted(C,key=lambda t:(sum(cartesian(p)[0] for p in t),sum(p[1] for p in t))); s.legs=[]; s.T=len(C); om=np.diag([1,r,r]).reshape(9); s.steps=[[],[]]; s.width=0
        for m in (0,1):
            fr=[]
            for t in s.tri:
                A=T2; ax=[]; es=ordered(t); k=0; legax=None
                for e in es:
                    if e in cut or (m and e==w): A=np.tensordot(A,om,axes=(k,0))
                    elif e not in inn:
                        if m==0: s.legs.append((t,e))
                        ax.append(e); k+=1
                    else:
                        A=np.moveaxis(np.tensordot(A,SEL6 if e in fr else LEG6,axes=(k,1 if e in fr else 0)),-1,k)
                        ax.append(e); k+=1
                L=[e for e in ax if e not in inn]; old=[e for e in ax if e in fr]; new=[e for e in ax if e in inn and e not in fr]
                A=np.transpose(A,[ax.index(e) for e in old+L+new]); pre=list(fr); fr=[e for e in fr if e not in old]+new; s.width=max(s.width,len(fr)); s.steps[m].append((pre,old,L,new,A.astype(np.float32),list(fr)))
        s.nl=len(s.legs); s.legid={(e):i for i,(t,e) in enumerate(s.legs)}
    def val(s,m,phi,grad=True):
        """Z and dZ/d(form of each leg) ; phi[i] in R^3"""
        q=[np.einsum('sxy,suv,y,v->xu',g,g,f,f).reshape(9).astype(np.float32) for f in phi]; st=[np.ones((),np.float32)]; ops=[]
        for pre,old,L,new,A,fr in s.steps[m]:
            M=A
            for e in L: M=np.tensordot(M,q[s.legid[e]],axes=(len(old),0))
            ops.append(M); E=st[-1]; st.append(np.tensordot(E,M,axes=([pre.index(e) for e in old],list(range(len(old))))))
        Z=float(st[-1])
        if not grad: return Z,None
        G=[None]*s.nl; R=np.ones((),np.float32)
        for i in range(len(s.steps[m])-1,-1,-1):
            pre,old,L,new,A,fr=s.steps[m][i]; keep=[e for e in pre if e not in old]; E=st[i]
            if L:
                X=np.tensordot(E,R,axes=([pre.index(e) for e in keep],[fr.index(e) for e in keep])) # old + new
                for z,e in enumerate(L):
                    Y=A
                    for z2 in range(len(L)-1,-1,-1):
                        if z2!=z: Y=np.tensordot(Y,q[s.legid[L[z2]]],axes=(len(old)+z2,0))
                    n=len(old); Y=np.moveaxis(Y,n,-1).reshape(-1,9); G[s.legid[e]]=np.einsum('sxy,suv,xu->yv',g,g,(X.reshape(-1)@Y).reshape(3,3))
            R2=np.tensordot(R,ops[i],axes=([fr.index(e) for e in new],[len(old)+k for k in range(len(new))])); cur=keep+old; R=np.transpose(R2,[cur.index(e) for e in pre]); st[i+1]=None
        return Z,G
def extreme(N,sgn,seed,its=int(os.environ.get('ITS','40'))):
    from scipy.optimize import minimize
    rng=np.random.default_rng(seed); x0=rng.normal(size=3*N.nl)
    def fun(x):
        p=x.reshape(-1,3); n=np.linalg.norm(p,axis=1); u=p/n[:,None]; Z0,G0=N.val(0,u); Z1,G1=N.val(1,u); F=np.log(Z1/Z0)
        G=np.array([((C+C.T)@v)/Z1-((A+A.T)@v)/Z0 for v,A,C in zip(u,G0,G1)]); G=(G-(G*u).sum(1)[:,None]*u)/n[:,None]; return -sgn*F,-sgn*G.reshape(-1).astype(float)
    return float(np.exp(-sgn*minimize(fun,x0,jac=True,method='L-BFGS-B',options=dict(maxiter=its,ftol=1e-7)).fun))
def line(o,d,n): return {frozenset((add(o,mul(D[d%6],t)),add(o,mul(D[d%6],t+1)))) for t in range(n)}
ROW=lambda b,x,y:[(a,b) for a in range(x,y+1)]
S0=ROW(0,-1,2); U5=ROW(1,-2,2); U4=ROW(2,-2,1); L5=ROW(-1,-1,3); L4=ROW(-2,0,3); U3=ROW(3,-2,0)
SH={'3|3':ROW(0,0,1)+ROW(1,-1,1)+ROW(-1,0,2),'54|54':S0+U5+U4+L5+L4,'54|5':S0+U5+U4+L5,'5|5':S0+U5+L5,'543|5':S0+U5+U4+U3+L5,'543|54':S0+U5+U4+U3+L5+L4}
def HX(a0,a1,row0,b=2): return [(x,y) for y in range(-b,b+1) for x in range(a0-3,a1+4) if a0<=x<=a1 and a0<=x+y<=a1 and (y or row0[0]<=x<=row0[1])]
SH.update({'std':HX(-2,3,(-1,2)),'rear2':HX(-1,3,(0,2)),'rear2b':HX(-1,3,(-1,2)),'front2':HX(-2,2,(-1,1)),'front2r4':HX(-3,2,(-2,1)),'front4':HX(-2,4,(-1,2))})
def window(name):
    if name=='S': return line((0,0),3,9)
    j=int(name[1]); p=(-j,0)
    if name[0]=='W': return line((0,0),3,j)|line(p,1,9)|line(p,5,9)            # wedge: 60 degrees on both sides
    if name[0] in 'AB': d=2 if name[0]=='A' else 1; return line((0,0),3,9)|line((j,0),d,9)|line((j,0),d+3,9)   # closing: slit behind, complete line j steps ahead of the front (j = 3, 2, 1)
    d=2 if name[0]=='L' else 1     # L: base line through (-j,0) in direction 120/-60 ; R: 60/-120
    return line((0,0),3,j)|line(p,d,9)|line(p,d+3,9)
if __name__=='__main__':
    for a in sys.argv[1:]:
        nm,win=a.split(':'); t0=time.time(); r=float(os.environ.get('R','1.04')); N=Net(SH[nm],window(win),frozenset(((0,0),(1,0))),r); lo=min(extreme(N,-1,s) for s in range(int(os.environ.get('RS','2')))); hi=max(extreme(N,1,s) for s in range(int(os.environ.get('RS','2'))))
        print('%-8s %-3s legs %2d triangles %2d width %d r %.3f ratio [%.4f, %.4f] f >= %.4f  t %.0f MB %.0f'%(nm,win,N.nl,N.T,N.width,r,lo,hi,1-lo/hi,time.time()-t0,resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6),flush=True)
