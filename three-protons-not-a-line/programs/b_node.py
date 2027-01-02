"""Search of the trial functions (floating point, fixed seeds) and program B for one node: certifies E(-a,0,b) >= z, a=ia/64, b=ib/64.  Used by node.py.   env SC = folder with the compiled programs"""
import sys, os, json, time, math, subprocess, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from b_levels import nu_float, certify, arb
SC=os.environ["SC"]; EPS0=1e-3; M=12
def pool(a,b,rng,nc=170,wide=False):
    """products of one-electron Gaussians, one electron close to a proton with even-tempered exponents, and random correlated functions"""
    K=[-a,0.,b]; one=[(k,x) for k in K for x in (.125,.32,.8,2.1,5.5)]; mids=[(-a/2,.4),(-a/2,1.25)]+([(b/2,.4),(b/2,1.25)] if b<5 else []); one+=mids; sm=[o for o in one if o[1]<5]; g=[]
    for i,(s,x) in enumerate(sm):
        for (t,y) in sm[i:]: g.append((x,0.,y,s,t))
    for k in K:
        for x in (13.,50.,190.,720.,2800.,11000.,45000.,190000.):
            for (t,y) in one:
                if x>1500 and not .2<y<3: continue
                if x>100 and not .15<y<6 : continue
                g.append((x,0.,y,k,t))
        for x in (3.,9.,36.):
            for t in K:
                for y in (.14,.35,.9,2.3): g.append((x+.35,-.35,y+.35,k,t))
    for _ in range(nc):
        s=[];x=[]
        for e in range(2):
            u=rng.random(); s.append(K[0] if u<.25 else 0. if u<.5 else b if u<(.7 if b<5 else .6) else -a*rng.random() if u<.87 or b>=5 else b*rng.random()); x.append(math.exp(rng.uniform(math.log(.12),math.log(5.))))
        q=math.exp(rng.uniform(math.log(.03),math.log(4.))); g.append((x[0]+q,-q,x[1]+q,*s))
    return np.array(g)
def poolc(a,b,rng,nc=170):
    """as pool, with functions displaced from the protons along the line (polarisation) for one electron, times smooth s functions for the other"""
    g=pool(a,b,rng,nc); K=[-a,0.,b]; e=[]; pa=[(k,x) for k in K for x in (.2,.6,1.7)]+[(-a/2,.7),(b/2,.7)]
    for (s,x) in [(k+d,x) for k in K for d in (-.35,.35) for x in (.45,1.1,2.6)]+[(k+d,8.) for k in K for d in (-.13,.13)]:
        for (t,y) in pa: e.append((x,0.,y,s,t))
    return np.vstack([g,np.array(e)])
def poolm(a,b,rng,nc=170):
    """as pool, and for b>=2.3: more functions for the state (molecule-ion at A, B) x (atom at C): bond functions displaced from the protons (polarisation), times s functions at C"""
    g=pool(a,b,rng,nc); K=[-a,0.]; e=[]
    ab=[(k,x) for k in K for x in (.18,.55,1.4,3.6,13.,50.,220.,1100.)]+[(-a*q,x) for q in (.12,.3,.5,.7,.88) for x in (.3,.75,1.9)]+[(q,x) for q in (-a-.35,.35) for x in (.35,1.)]+[(-a*q,5.) for q in (.12,.88)]
    for (s,x) in ab:
        for y in (.13,.3,.7,1.8,5.):
            if x<100 or .2<y<3: e.append((x,0.,y,s,b))
    for y in (16.,60.,250.,1100.,6000.,35000.,190000.):
        for (s,x) in ab:
            if .25<x<2.5: e.append((x,0.,y,s,b))
    for y in (.3,.7,1.8):                                     # polarisation of the atom at C
        for d in (-.4,.4):
            for (s,x) in ab:
                if .25<x<2.5 and s in (-a,0.): e.append((x,0.,y,s,b+d))
    return np.vstack([g,np.array(e)])
def poolw(a,b,rng,nc=110):
    """third proton far away: (i) both electrons at the pair A, B (molecule and ionic states), (ii) one at the pair and one at C, products with a finer set of exponents because r12 is large there"""
    K=[-a,0.]; one=[(k,x) for k in K for x in (.11,.27,.65,1.6,4.2)]+[(-a/2,.4),(-a/2,1.25)]; g=[]
    for i,(s,x) in enumerate(one):
        for (t,y) in one[i:]: g.append((x,0.,y,s,t))
    for k in K:
        for x in (12.,45.,170.,650.,2600.,11000.,45000.,190000.):
            for (t,y) in one:
                if x<1500 or .2<y<3: g.append((x,0.,y,k,t))
        for x in (3.,9.,36.):
            for t in K:
                for y in (.14,.35,.9,2.3): g.append((x+.35,-.35,y+.35,k,t))
    pa=[(k,x) for k in K for x in (.2,.6,1.7)]+[(-a/2,.7)]
    for (s,x) in [(k+d,x) for k in K for d in (-.35,.35) for x in (.45,1.1,2.6)]+[(k+d,8.) for k in K for d in (-.13,.13)]:
        for (t,y) in pa: g.append((x,0.,y,s,t))
    for _ in range(nc):
        s=[rng.choice([-a,0.]) if rng.random()<.6 else -a*rng.random() for _ in (0,1)]; x=np.exp(rng.uniform(math.log(.12),math.log(5.),2)); q=math.exp(rng.uniform(math.log(.03),math.log(4.))); g.append((x[0]+q,-q,x[1]+q,*s))
    # molecule-ion state at A, B: s functions at the protons are not enough (residual times r12), displaced functions describe the polarisation of the bond
    ab=[(k,x) for k in K for x in (.105,.22,.46,.97,2.1,4.6,11.,30.,90.,320.,1300.,7000.,50000.)]+[(-a*q,x) for q in (.12,.3,.5,.7,.88) for x in (.3,.75,1.9)]+[(q,x) for q in (-a-.35,.35) for x in (.35,1.)]+[(-a*q,5.) for q in (.12,.88)]
    for (s,x) in ab:
        for y in (.11,.25,.58,1.4,3.6,10.): 
            if x*y<3e3 and (x<1e3 or .2<y<3): g.append((x,0.,y,s,b))
    for y in (30.,100.,400.,1800.,9000.,60000.):
        for (s,x) in ab:
            if x<3 and (y<2000 or .2<x<2.5): g.append((x,0.,y,s,b))
    for x in (.13,.3,.8,2.):
        for y in (.13,.3,.8,2.):
            if x<=y: g.append((x,0.,y,b,b))
    return np.array(g)
def write(fn,a,b,z,g,co,nd):
    L=a+b; R=max(5.,L+3); beta=5/R**2; J0=-8-math.ceil(math.log(R/5)/.42-1e-9)
    with open(fn,"w") as f:
        f.write("1 3\n%r\n0.0\n%r\n%r %r %r %d 16 %d %d\n"%(-a,b,z,EPS0,beta,J0,len(g),nd))
        for i,h in enumerate(g): f.write(" ".join(repr(float(x)) for x in ([*h] if co is None else [*h,*co[i]]))+"\n")
def basis(X,lam):
    """columns Y with Y^T G Y=1, G=form(lam)+.8(O+B2) after scaling to unit diagonal: tight functions have very large diagonal elements and must not be scaled by their overlap (rounding noise)"""
    G=X[1]-lam*X[2]+lam*lam*X[3]+.8*(X[0]+X[3]); d=1/np.sqrt(np.diag(G)); o,v=np.linalg.eigh(G*d*d[:,None]); k=o>3e-12; return (v[:,k]/np.sqrt(o[k]))*d[:,None]
def low(F,l):
    """eigenvalues of the form in the metric O+B2 (exact at the level of the basis)"""
    w,c=np.linalg.eigh(F[0]-l*F[1]+l*l*F[2]); return .8*w/np.maximum(1-w,1e-3),c
def lev(a,b,eps0):
    e=[nu_float(a,b,eps0,M,0,j) for j in range(6)]; return e,nu_float(a,b,eps0,M,1,0)
def count(al,p,lam):
    """number N of pairs of m=0 levels below lam and number J of levels used, or None"""
    if 2*p<lam: return None
    for J in range(1,len(al)):
        if al[0]+al[J]>=lam: N=sum(1 for i in range(J) for k in range(i,J) if al[i]+al[k]<lam); return (N,J) if N>0 else (0,J)
    return None
def node(ia,ib,flag,z,threads,seed=11,nc=170):
    a,b=ia/64,ib/64; t0=time.time(); U=1/a+1/b+1/(a+b); r=dict(ia=ia,ib=ib,flag=flag,z=z,planned=z); lam=z-U; tag="%s/q%d_%d"%(SC,ia,ib); Ue=1/arb(a)+1/arb(b)+1/(arb(a)+arb(b))
    if not flag:      # E_el >= 2 e1
        nu=math.ceil((lam/2+1e-7)*1e7)/1e7; mm=M; ok=certify(a,b,0.,M,0,0,nu)
        if not ok[0]: mm=16; ok=certify(a,b,0.,16,0,0,nu)
        r.update(kind="N0",nu=nu,M=mm,ok=bool(ok[0]) and bool(2*arb(nu)>=arb(z)-Ue),sec=round(time.time()-t0,1)); return r
    e,p=lev(a,b,EPS0); al=[x-2e-6 for x in e]; p-=2e-6
    if count(al,p,lam) is None: r.update(ok=False,why="levels",lev=al,p=p); return r
    g=(poolw if b>=8 else poolm if b>=3.3 else pool)(a,b,np.random.default_rng(seed),nc if b<8 else 200 if nc<200 else 330); n=len(g); write(tag+".f",a,b,z,g,None,0); subprocess.run([SC+"/b_form1","F",tag+".f",tag+".o",str(threads)],check=True); X=np.fromfile(tag+".o").reshape(5,n,n); os.remove(tag+".f"); os.remove(tag+".o"); r["tf"]=round(time.time()-t0,1)
    d=1/np.sqrt(np.diag(X[0])); X*=d[None,:,None]; X*=d[None,None,:]; r["up"]=up=float(np.linalg.eigvalsh((lambda Z:Z.T@X[4]@Z)((lambda q:q[1][:,q[0]>1e-10]/np.sqrt(q[0][q[0]>1e-10]))(np.linalg.eigh(X[0]))))[0]+U); r["n"]=n
    Y=basis(X,lam); F=[Y.T@X[q]@Y for q in (1,2,3)]
    best=(9.,); tried=[]      # the matrices do not depend on z: the level z >= planned with the deepest N-th direction is taken
    for zz in [z]+[round(z+(up-.008-z)*q/14,5) for q in range(1,15)]:
        c=count(al,p,zz-U)
        if zz<z or c is None or not 1<=c[0]<=6: continue
        l=zz-U; w=low(F,l)[0][:c[0]+1]; tried.append((zz,c[0],round(float(w[c[0]-1]),5)))
        if w[c[0]-1]<best[0]: best=(float(w[c[0]-1]),zz,c,[round(float(x),5) for x in w])
    r["tried"]=tried
    if not best[0]<-2e-4: r.update(ok=False,why="form",w=best[3] if len(best)>3 else None,sec=round(time.time()-t0,1)); return r
    _,z,(N,J),r["w"]=best; w=r["w"]; lam=z-U; lm=arb(z)-Ue; r.update(z=z,kind="N%d"%N,J=J); need=[(0,i,al[i]) for i in range(J+1)]+[(1,0,p)]; cs=[certify(a,b,EPS0,M,m,j,round(nu,7)) for m,j,nu in need]; r["levels"]=[[m,j,round(nu,7),bool(x[0])] for (m,j,nu),x in zip(need,cs)]; r["eps0"]=EPS0
    A=[arb(x[2]) for x in r["levels"]]; okl=all(x[3] for x in r["levels"]) and bool(2*A[-1]>=lm) and bool(A[0]+A[J]>=lm) and all(A[i]<=A[i+1] for i in range(J)) and sum(1 for i in range(J) for k in range(i,J) if not bool(A[i]+A[k]>=lm))<=N
    r["tl"]=round(time.time()-t0,1)
    del F,Y; keep=np.arange(n); goal=.8*w[N-1]                # leave out functions while three quarters of the depth remain
    def solve(ix):
        S=X[np.ix_(range(4),ix,ix)]; Y=basis(S,lam); w,c=low([Y.T@S[q]@Y for q in (1,2,3)],lam); C=Y@c[:,:N]; return w,C,(C**2).sum(1)/(Y**2).sum(1)      # loss when the function is left out
    _,C0,imp=solve(keep); f=.7
    while f<.97:
        ix=np.sort(keep[np.argsort(-imp)[:int(f*len(keep))]]); wn,cn,im=solve(ix)
        if wn[N-1]<=goal: keep,C0,imp=ix,cn,im; r["w"]=[round(float(x),5) for x in wn[:N+1]]
        else: f=1-(1-f)/2
    g=g[keep]; co=C0*d[keep][:,None]; r["nc"]=len(keep); r["tp"]=round(time.time()-t0,1); write(tag+".c",a,b,z,g,co,N); q=subprocess.run([SC+"/b_form1","C",tag+".c",str(threads)],capture_output=True,text=True).stdout.strip().split("\n")
    if not os.environ.get("KEEP"): os.remove(tag+".c")
    r.update(form=q[-3:-1],ok=okl and q[-1]=="RESULT form NEGATIVE nd %d z %.10f"%(N,z),res=q[-1],sec=round(time.time()-t0,1)); return r
