"""states.py  finite checks (numpy only, < 200 MB).
A  second order: Hubbard on 5 sites (whole Fock space) against Heisenberg with J = 4 t^2/U; charge gap
B  localisation by Majorana averages on the even algebra
C  the unital spin algebra s = S + eta inside the even on-site algebra
D  target T on planar cubic graphs (K4 with two corners cut, cube) with electrons: spinon pair, holon, doublon, disc charge, disc spin, Gamma
E  exchange signs by the three-path rule
F  pulling a half spin out of a localised hole
Every part has a control that must fail."""
import numpy as np, itertools, resource, sys
rng=np.random.default_rng(7); bad=0
def rep(name,ok,info=''):
    global bad
    if not ok: bad+=1
    print(('ok   ' if ok else 'BAD  ')+name,info,flush=True)
def jw(M):
    Z=np.diag([1.,-1.]); a=np.array([[0,1.],[0,0]]); I=np.eye(2); out=[]
    for m in range(M):
        r=np.eye(1)
        for k in range(M): r=np.kron(r,Z if k<m else a if k==m else I)
        out.append(r)
    return out
# ---------- A
def partA():
    n=5; c=jw(2*n); D=4**n
    t=np.zeros((n,n))
    for i in range(n):
        for j in range(i): t[i,j]=rng.uniform(.3,1.)
    num=[c[2*i].T@c[2*i]+c[2*i+1].T@c[2*i+1] for i in range(n)]
    K=sum((x-np.eye(D))@(x-np.eye(D))/2 for x in num); N=np.diag(sum(num)).round().astype(int)
    T=np.zeros((D,D))
    for i in range(n):
        for j in range(i):
            for s in (0,1):
                h=c[2*i+s].T@c[2*j+s]; T+=t[i,j]*(h+h.T)
    sx=np.array([[0,1],[1,0]])/2; sy=np.array([[0,-1j],[1j,0]])/2; sz=np.diag([.5,-.5])
    def op(s,i):
        r=np.eye(1)
        for k in range(n): r=np.kron(r,s if k==i else np.eye(2))
        return r
    SS={(i,j):sum(op(s,i)@op(s,j) for s in (sx,sy,sz)).real for i in range(n) for j in range(i)}
    Hs=sum(4*t[i,j]**2*(SS[i,j]-np.eye(2**n)/4) for i,j in SS); es=np.linalg.eigvalsh(Hs); bad2=np.linalg.eigvalsh(Hs/2)
    err=[];ctl=[];cg=[]
    for U in (40.,80.,160.):
        H=T+U*K; e0=np.linalg.eigvalsh(H[np.ix_(N==n,N==n)]); err.append(abs(U*e0[:2**n]-es).max()); ctl.append(abs(U*e0[:2**n]-bad2).max())
        cg.append(min(np.linalg.eigvalsh(H[np.ix_(N==q,N==q)])[0] for q in range(2*n+1) if q!=n)-e0[0]-U/2)
    rep('A spectrum U*E -> Heisenberg 4t^2',err[2]<.2 and err[0]/err[1]>3.3 and err[1]/err[2]>3.3,np.round(err,4))
    rep('A control (J=2t^2) fails',min(ctl)>1,np.round(ctl,3))
    rep('A charged levels at U/2 - O(t), uniformly in U',abs(cg[2]-cg[1])<.3 and max(abs(x) for x in cg)<12,np.round(cg,3))
# ---------- B, C
def partBC():
    c=jw(6); g=[x+x.T for x in c]+[1j*(x-x.T) for x in c]; D=64
    par=np.eye(D)
    for x in c: par=par@(np.eye(D)-2*x.T@x)
    A=rng.normal(size=(D,D)); ev=(A+par@A@par)/2; odd=(A-par@A@par)/2
    out=[g[m] for m in (2,3,4,5,8,9,10,11)]       # Majoranas of sites 1,2
    def av(A):
        for m in out: A=(A+m@A@m)/2
        return A
    inn=[g[m] for m in (0,1,6,7)]                 # site 0
    mons=[np.eye(D)]
    for m in inn: mons+= [x@m for x in mons]
    def inside(A): return np.linalg.norm(A-sum(np.trace(x.conj().T@A)/D*x for x in mons))
    def comm(A): return max(np.linalg.norm(A@m-m@A) for m in out)
    E=av(ev); rep('B average of an even operator lies on site 0',inside(E)<1e-9 and np.linalg.norm(E)>1e-3)
    Eo=av(odd); rep('B control: averages of an odd operator miss its part on site 0',np.linalg.norm(Eo-sum(np.trace(x.conj().T@odd)/D*x for x in mons))>1e-3)
    up,dn=c[0],c[1]; S=[(up.T@dn+dn.T@up)/2,(-1j*up.T@dn+1j*dn.T@up)/2,(up.T@up-dn.T@dn)/2]
    p=up.T@dn.T; eta=[(p+p.T)/2,(-1j*p+1j*p.T)/2,(up.T@up+dn.T@dn-np.eye(D))/2]
    s=[2*(a+b) for a,b in zip(S,eta)]; I=np.eye(D); n0=up.T@up+dn.T@dn; P=I-(n0-I)@(n0-I)
    f=lambda s:max([np.linalg.norm(x@x-I) for x in s]+[np.linalg.norm(s[0]@s[1]-1j*s[2])])
    rep('C s=2(S+eta) is a unital Pauli algebra, commutes with P, equals 2S on P',f(s)<1e-9 and max(np.linalg.norm(x@P-P@x) for x in s)<1e-9 and max(np.linalg.norm((x-2*y)@P) for x,y in zip(s,S))<1e-9)
    rep('C control: 2S alone is not unital',f([2*x for x in S])>1)
# ---------- D: sparse states {(arrows, occupation)}: amplitude; modes 2e (up), 2e+1 (down)
class G:
    def __init__(s,edges,faces):
        s.E=edges; s.V=1+max(max(e) for e in edges); s.inc=[[k for k,e in enumerate(edges) if v in e] for v in range(s.V)]
        s.F=[[s.eid(f[i],f[(i+1)%len(f)]) for i in range(len(f))] for f in faces]; s.Fv=faces
    def eid(s,a,b): return [k for k,e in enumerate(s.E) if set(e)=={a,b}][0]
    def I(s,a,v): return [e for e in s.inc[v] if s.E[e][a>>e&1]==v]
def add(d,k,x):
    y=d.get(k,0)+x
    if abs(y)<1e-13: d.pop(k,None)
    else: d[k]=y
def lin(*ts):
    d={}
    for x,s in ts:
        for k,v in s.items(): add(d,k,x*v)
    return d
def dot(a,b): return sum(np.conj(v)*b.get(k,0) for k,v in a.items())
def nrm(a): return np.sqrt(sum(abs(v)**2 for v in a.values()))
def canon(I,slot):                   # pairs of one triangle: list of ({site:spin},amp); slot = spin of the free site or None
    I=sorted(I); r=[({},1.)]
    if len(I)%2: r=[({I[-1]:slot},1.)]; I=I[:-1]
    if I: r=[({**x,I[0]:s,I[1]:1-s},y*(1-2*s)/np.sqrt(2)) for x,y in r for s in (0,1)]
    return r
def prod(parts):
    r=[({},1.)]
    for p in parts: r=[({**x,**u},a*b) for x,a in r for u,b in p]
    return r
def occ_set(o,cfg):
    for e,s in cfg.items(): o=(o&~(3<<2*e))|(1<<(2*e+s))
    return o
def move(g,st,path,src,dst,R):       # reverse the arrows on path; R = triangles touched; odd vertices src before, dst after (same order of spins)
    flip=sum(1<<e for e in path); out={}; cache={}
    for (a,o),amp in st.items():
        if any(len(g.I(a,v))%2!=(v in src) for v in R): continue
        M=[e for v in R for e in g.I(a,v)]
        if any((o>>2*e&3) not in (1,2) for e in M): continue
        sp={e:0 if (o>>2*e&3)==1 else 1 for e in M}
        for sl in itertools.product((0,1),repeat=len(src)):
            key=(a,sl)
            if key not in cache:
                sd=dict(zip(src,sl)); dd=dict(zip(dst,sl)); b=a^flip
                cache[key]=(prod([canon(g.I(a,v),sd.get(v)) for v in R]),prod([canon(g.I(b,v),dd.get(v)) for v in R]))
            A,B=cache[key]; ov=sum(x for u,x in A if u==sp)
            if ov:
                for u,x in B: add(out,(a^flip,occ_set(o,u)),amp*ov*x)
    return out
def pairs(g,st,path,x,y,chi,R):      # creates two half spins at x,y in the state chi[sx][sy]
    flip=sum(1<<e for e in path); out={}
    for (a,o),amp in st.items():
        if any(len(g.I(a,v))%2 for v in R): continue
        M=[e for v in R for e in g.I(a,v)]
        if any((o>>2*e&3) not in (1,2) for e in M): continue
        sp={e:0 if (o>>2*e&3)==1 else 1 for e in M}; ov=sum(q for u,q in prod([canon(g.I(a,v),None) for v in R]) if u==sp)
        if ov:
            for sx in (0,1):
                for sy in (0,1):
                    if chi[sx][sy]:
                        for u,q in prod([canon(g.I(a^flip,v),{x:sx,y:sy}.get(v)) for v in R]): add(out,(a^flip,occ_set(o,u)),amp*ov*q*chi[sx][sy])
    return out
def state(g,odd):                    # odd: {v: spin}; uniform sum over the orbit
    d={};cnt=0
    for a in range(1<<len(g.E)):
        if all(len(g.I(a,v))%2==(v in odd) for v in range(g.V)):
            cnt+=1
            for u,x in prod([canon(g.I(a,v),odd.get(v)) for v in range(g.V)]): add(d,(a,occ_set(0,u)),x)
    return {k:v/np.sqrt(cnt) for k,v in d.items()}
def cop(m,dag,a,o):                  # fermion operator with the sign of the lower modes
    if (o>>m&1)==(1 if dag else 0): return None
    return o^(1<<m),1-2*(bin(o&((1<<m)-1)).count('1')&1)
def O(g,st,x,mode,dag,emp=None):     # acts on the free site f_x(a); mode 0 up, 1 down
    d={}
    for (a,o),v in st.items():
        I=g.I(a,x)
        if len(I)%2==0: continue
        r=cop(2*max(I)+mode,dag,a,o)
        if r: add(d,(a,r[0]),v*r[1])
    return d
def sp(st,w,which):                  # sum of w(a,e) S_e^which ; which 'z','+','-'
    d={}
    for (a,o),v in st.items():
        for e,x in w(a):
            q=o>>2*e&3
            if q not in (1,2): continue
            if which=='z': add(d,(a,o),v*x*(.5 if q==1 else -.5))
            elif which=='+' and q==2: add(d,(a,o^(3<<2*e)),v*x)
            elif which=='-' and q==1: add(d,(a,o^(3<<2*e)),v*x)
    return d
def disc(g,D): return lambda a:[(e,1) for v in D for e in g.I(a,v)]
def QD(g,D,a,o): return sum(bin(o>>2*e&3).count('1')-1 for v in D for e in g.I(a,v))
def Cv(g,st,v): return move(g,st,[],[],[],[v])
def W(g,st,h): return move(g,st,g.F[h],[],[],g.Fv[h])
cut=G([(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,6),(2,7),(4,6),(5,7),(6,7)],[[0,1,2],[3,4,5],[0,1,6,4,3],[0,2,7,5,3],[1,2,7,6],[4,5,7,6]])   # K4 with two corners cut: the number of edges must be even
cube=G([(0,1),(1,2),(2,3),(3,0),(4,5),(5,6),(6,7),(7,4),(0,4),(1,5),(2,6),(3,7)],[[0,1,2,3],[4,5,6,7],[0,1,5,4],[1,2,6,5],[2,3,7,6],[3,0,4,7]])
def partD(name,g,x,y):
    dif=lambda a,b:nrm(lin((1,a),(-1,b)))
    gs=state(g,{}); ok=abs(nrm(gs)-1)<1e-9 and all(dif(Cv(g,gs,v),gs)<1e-9 for v in range(g.V)) and all(dif(W(g,gs,h),gs)<1e-9 for h in range(len(g.F)))
    rep('D %s ground state: all C=1, W=1'%name,ok,'%d terms'%len(gs))
    allv=range(g.V); tot=disc(g,allv); res=[]
    for kind,dag in (('holon',False),('doublon',True)):
        for s in (0,1):
            p=state(g,{x:0,y:s}); h=O(g,p,x,1 if dag else 0,dag); q=1 if dag else -1
            r=[abs(nrm(h)-1)<1e-9]
            r+=[all(QD(g,allv,a,o)==q for a,o in h)]
            r+=[dif(sp(h,tot,'z'),lin((.5-s,h)))<1e-9]
            other=O(g,state(g,{x:0,y:0}),x,1 if dag else 0,dag)
            r+=[dif(sp(h,tot,'+'),lin((s,other)))<1e-9]
            Dx=[x]+[v for v in allv if v not in (x,y)][:2]
            r+=[max(nrm(sp(h,disc(g,Dx),w)) for w in 'z+-')<1e-9, all(QD(g,Dx,a,o)==q for a,o in h)]
            r+=[dif(sp(h,disc(g,[y]),'z'),lin((.5-s,h)))<1e-9, all(QD(g,[y],a,o)==0 for a,o in h)]
            r+=[all(dif(Cv(g,h,v),h)<1e-9 for v in allv if v not in (x,y))]
            fr=[k for k in range(len(g.F)) if x not in g.Fv[k] and y not in g.Fv[k]]
            r+=[len(fr)>0 and all(dif(W(g,h,k),h)<1e-9 for k in fr)]
            res.append((kind,s,all(r)))
    rep('D %s holon and doublon: norm, charge, spin, discs, vacuum elsewhere'%name,all(z[2] for z in res),'%d cases, free faces %d'%(len(res),len(fr)))
    wrong=sp(state(g,{x:0,y:0}),disc(g,[x]),'z'); rep('D %s control: with the electron still there the disc has spin 1/2'%name,nrm(wrong)>.4)
    n=len(g.E); ok=True; viol=0
    for _ in range(4000):
        a=int(rng.integers(1<<n)); o=int(rng.integers(1<<2*n)); D=[v for v in allv if rng.random()<.5]
        two=sum(1 for v in D for e in g.I(a,v) if (o>>2*e&3) in (1,2))      # 2 S^3 mod 2
        gam=(-1)**(two+QD(g,D,a,o)); ins=[e for e in range(n) if g.E[e][0] in D and g.E[e][1] in D]; bd=[e for e in range(n) if (g.E[e][0] in D)!=(g.E[e][1] in D)]
        bnd=(-1)**(len(ins)+sum(1 for e in bd if g.E[e][a>>e&1] in D)); ok&=(gam==bnd); viol+=((-1)**two!=bnd)
    rep('D %s Gamma_D = boundary signs on 4000 random basis states of the whole space'%name,ok); rep('D %s control: rotation alone is not'%name,viol>1000,viol)
def partE(name,g,i,j,k,l,Zs=None):   # paths of one edge; h = O t O*
    ed={v:g.eid(i,v) for v in (j,k,l)}; cyc={j:k,k:l,l:j}
    def tt(st,to,fr,vis):
        leg=to if fr==i else fr
        if vis:                          # flux attached: sign of the arrow on the next leg
            z=ed[cyc[leg]]; st={q:v*(1-2*(q[0]>>z&1)) for q,v in st.items()}
        return move(g,st,[ed[leg]],[fr],[to],[fr,to])
    def other(st,to,fr,vis,odd):         # spin of a second odd vertex is a spectator: R contains only fr,to
        return tt(st,to,fr,vis)
    def hop(st,to,fr,vis,kind):
        if kind=='spinon': return tt(st,to,fr,vis)
        md,dg=(0,False) if kind=='holon' else (1,True)
        return O(g,tt(O(g,st,fr,md,not dg),to,fr,vis),to,md,dg)
    out={}
    for kind in ('spinon','holon','doublon'):
        for vis in (0,1):
            s=state(g,{j:0,l:0})
            if kind!='spinon':
                md,dg=(0,False) if kind=='holon' else (1,True); s=O(g,O(g,s,j,md,dg),l,md,dg)
            A=hop(hop(hop(s,i,j,vis,kind),k,i,vis,kind),i,l,vis,kind); B=hop(hop(hop(s,i,l,vis,kind),k,i,vis,kind),i,j,vis,kind)
            r=dot(B,A)/nrm(B)**2; out[kind,vis]=(round(float(r),6),nrm(lin((1,A),(-r,B)))<1e-9 and nrm(A)>.1)
    want={('spinon',0):1,('holon',0):-1,('doublon',0):-1,('spinon',1):-1,('holon',1):1,('doublon',1):1}
    rep('E %s exchange signs (0 plain, 1 with flux)'%name,all(out[q]==(want[q],True) for q in want),{q[0]+str(q[1]):v[0] for q,v in out.items()})
def partF(g):
    gs=state(g,{}); e=g.eid(0,1); h={}
    for (a,o),v in gs.items():
        r=cop(2*e,False,a,o)
        if r: add(h,(a,r[0]),v*r[1])
    h=lin((1/nrm(h),h)); x1,y=3,6; path=[g.eid(3,7),g.eid(7,6)]; R=[3,7,6]; dif=lambda a,b:nrm(lin((1,a),(-1,b)))
    for s in (0,1):
        p=pairs(g,h,path,x1,y,[[0,0],[0,0]] if 0 else [[1-s,s],[0,0]],R)
        Dx=[0,1,3]; r=[abs(nrm(p)-1)<1e-9]
        r+=[all((-1)**sum(len(g.I(a,v)) for v in Dx)==-1 and QD(g,[y],a,o)==0 and QD(g,range(8),a,o)==-1 for a,o in p)]
        r+=[dif(sp(p,disc(g,[y]),'z'),lin((.5-s,p)))<1e-9, all(dif(Cv(g,p,v),p)<1e-9 for v in (2,4,5,7))]
        rep('F cube: half spin pulled out of c_e Omega to y, spin %d'%s,all(r),r)
    rep('F control: before, the disc has Gamma=+1',all((-1)**sum(len(g.I(a,v)) for v in [0,1,3])==1 for a,o in h))
partBC(); partA(); partD('cut K4',cut,0,1); partD('cube',cube,0,2)
K4=G([(0,1),(0,2),(0,3),(1,2),(2,3),(3,1)],[[0,1,2],[0,2,3],[0,3,1],[1,2,3]])
partE('K4',K4,0,1,2,3); partE('cut K4',cut,0,1,2,3); partE('cube',cube,0,1,3,4); partE('cube mirrored',cube,0,1,4,3)
partF(cube)
print('peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20); print('RESULT','ALL PASSED' if bad==0 else '%d BAD'%bad); sys.exit(bad>0)
