"""Maker of the certificate for six colours. FLOATING POINT; it plays no role in the proof: programs 3 and 4 check what it writes.
A convex problem (exponential cones and semidefinite blocks, solver Clarabel) gives the multipliers for a value of w; a first-order method then improves y and finds the length of the interval.
usage: make_cert6.py q wstart wend outfile cap safe      (for example 6 0 1.0721 new.txt 3 0.00012; about 20 minutes). Needs numpy, scipy, clarabel, python-flint.
Other settings or another version of the solver give other numbers than those in the published file; every file that programs 3 and 4 accept is as good."""
import itertools, os, sys, time
import numpy as np, clarabel
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from prog3 import past_region
# q-state Potts, colour label 0 = favoured colour. Convex problem: largest entropy bound of a state with density t.
# cube law mu (orbits), shell law nu of the 7-site star (centre has its exact conditional law), infrared rows, reflection blocks.
from scipy.integrate import quad
from scipy.special import ive
from scipy.sparse import csr_matrix, coo_matrix, vstack, hstack, csc_matrix
def patterns(n,m):
    out=[()]
    for _ in range(n): out=[p+(c,) for p in out for c in range(min(max(p,default=0)+1,m)+1)]
    return np.array(out,np.int8).reshape(-1,n)
def canon(A):
    B=np.zeros_like(A); m=np.zeros(len(A),np.int8); mp=np.zeros((len(A),12),np.int8); r=np.arange(len(A))
    for j in range(A.shape[1]):
        a=A[:,j]; new=(a>0)&(mp[r,a]==0); m=m+new; mp[r[new],a[new]]=m[new]; B[:,j]=np.where(a>0,mp[r,a],0)
    return B
key=lambda A: (A.astype(np.int64)*(9**np.arange(A.shape[1])[::-1])).sum(1)
def Jx(x): return quad(lambda s: np.prod([ive(a,2*s) for a in x]),0,30,limit=500,epsabs=1e-13)[0]+quad(lambda u: np.prod([ive(a,2/u**2) for a in x])*2/u**3,0,30**-.5,limit=500,epsabs=1e-13)[0]
J0=Jx((0,0,0)); J1=J0-1/6; J2=Jx((1,1,0)); J3=Jx((1,1,1)); J=np.array([J0,J1,J2,J3,6*J1-J0-4*J2])
def ray(m):
    s=[1]*(3-m)+[-1]*m; return np.array([1,sum(s),s[0]*s[1]+s[0]*s[2]+s[1]*s[2],s[0]*s[1]*s[2],0.])
def sq(a): return np.array([1+1.5*a*a,6*a,6*a*a,0,1.5*a*a])
FL=[('ray',m) for m in range(4)]+[('sq',a) for a in (-2.,-1.,-.7,-.55,-.45,-.4,-.35,-.3,-.25,-.2,-.1,.1,.2,.33,.6,1.)]+[('diff',0),('sin',0),('cc',0)]
def Fvec(f):
    k,a=f
    return ray(a) if k=='ray' else sq(a) if k=='sq' else np.array([1.,0,-2,0,1]) if k=='diff' else np.array([1.,0,0,0,-1]) if k=='sin' else np.array([1.,0,0,0,1])
FM=np.array([Fvec(f) for f in FL])
V=list(itertools.product((0,1),repeat=3)); IV={v:i for i,v in enumerate(V)}
G8=[[IV[tuple(v[pm[i]]^fl[i] for i in range(3))] for v in V] for pm in itertools.permutations(range(3)) for fl in itertools.product((0,1),repeat=3)]
DV=np.array([[sum(abs(a-b) for a,b in zip(u,v)) for v in V] for u in V])
AX=[(0,1),(2,3),(4,5)]  # star neighbours +x,-x,+y,-y,+z,-z
G6=[[AX[pm[i]][j^fl[i]] for i in range(3) for j in (0,1)] for pm in itertools.permutations(range(3)) for fl in itertools.product((0,1),repeat=3)]
fallf=lambda q,n: np.prod([q-1-i for i in range(int(n))],initial=1.0)
def orbits(C,gens): # orbit label by smallest key
    k=np.min([key(canon(C[:,g])) for g in gens],axis=0); u,o=np.unique(k,return_inverse=True); return o,len(u)
def irreps(perms,n): # orthonormal bases of the isotypic pieces of the face group D4 given as index permutations (list of (perm, g2x2))
    out=[]
    for name,chi in (('A1',lambda g:1),('A2',lambda g:round(np.linalg.det(g))),('B1',lambda g:1 if g[0][1]==0 else -1),('B2',lambda g:round(np.linalg.det(g))*(1 if g[0][1]==0 else -1))):
        P=np.zeros((n,n))
        for p,g in perms: P[p,np.arange(n)]+=chi(g)/len(perms)
        out.append(P)
    P=np.zeros((n,n))   # E: odd in the first coordinate, even in the second (diagonal subgroup)
    dg=[(p,g) for p,g in perms if g[0][1]==0]
    for p,g in dg: P[p,np.arange(n)]+=g[0][0]/len(dg)
    out.append(P); res=[]
    for P in out:
        ev,U=np.linalg.eigh((P+P.T)/2); U=U[:,ev>.5]
        if U.shape[1]: res.append(U)
    return res
class Model:
    def __init__(s,q,std=True):
        s.q=q; m=q-1; C=s.C=patterns(8,m); s.nfac=np.array([fallf(q,k) for k in range(9)]); s.fac=s.nfac[C.max(1)]; s.orb,s.no=orbits(C,G8); s.raw=np.bincount(s.orb,s.fac); s.fr=s.fac/s.raw[s.orb]
        s.toO=lambda x: np.bincount(s.orb,x*s.fr,s.no)     # functional sum mu_o * out_o when x is a function on patterns
        st=[g for g in G8 if g[7]==7]; s.cc,s.nc=orbits(C,st); H=C[:,:7]; s.hh,s.nh=orbits(H,[g[:7] for g in st])
        rc=np.bincount(s.cc,s.fac,s.nc); hu=np.unique(key(H),return_index=True)[1]; rh=np.zeros(s.nh); np.add.at(rh,s.hh[hu],s.nfac[H[hu].max(1)])
        s.c2h=np.zeros(s.nc,int); s.c2h[s.cc]=s.hh; s.ratio=rc/rh[s.c2h]; s.hu=hu; _,s.h7=np.unique(key(H),return_inverse=True); s.s8=np.where(C[:,7]>H.max(1),q-1.-H.max(1),1.)
        s.W=csr_matrix((s.fr,(s.cc,s.orb)),shape=(s.nc,s.no)); s.W.sum_duplicates(); s.Hd=csr_matrix((s.fr,(s.hh,s.orb)),shape=(s.nh,s.no))
        pa=lambda f,d: np.mean([f(C[:,i],C[:,j]) for i in range(8) for j in range(8) if DV[i,j]==d],axis=0)
        s.E1=s.toO(pa(lambda a,b:a==b,1)); s.TH=s.toO((C==0).mean(1)); s.P=np.array([s.TH]+[s.toO(pa(lambda a,b:(a==0)&(b==0),r)) for r in (1,2,3)])
        s.e11=s.P[1]; s.mix=s.toO(pa(lambda a,b:(a==0)!=(b==0),1)); s.es=s.toO(pa(lambda a,b:(a==b)&(a>0),1)); s.ed=1-s.e11-s.mix-s.es
        # star
        S=s.S=patterns(6,m); s.sfac=s.nfac[S.max(1)]; s.so,s.ns=orbits(S,G6); s.sraw=np.bincount(s.so,s.sfac); s.sfr=s.sfac/s.sraw[s.so]; s.toS=lambda x: np.bincount(s.so,x*s.sfr,s.ns)
        s.P200=s.toS(((S[:,[0,2,4]]==0)&(S[:,[1,3,5]]==0)).mean(1)); mS=S.max(1)
        s.ei=np.concatenate([np.nonzero(c<=np.minimum(mS+1,m))[0] for c in range(m+1)]); s.ec=np.concatenate([np.full((c<=np.minimum(mS+1,m)).sum(),c) for c in range(m+1)])
        s.emu=np.where(s.ec<=mS[s.ei],1.,q-1.-mS[s.ei]); s.en=(S[s.ei]==s.ec[:,None]).sum(1); s.X=np.column_stack([s.ec,S[s.ei]]).astype(np.int8)
        # octahedron entropy: s_5 given s_0..s_4
        st5=[g for g in G6 if g[5]==5]; s.c5,s.nc5=orbits(S,st5); s.h5,s.nh5=orbits(S[:,:5],[g[:5] for g in st5]); r5=np.bincount(s.c5,s.sfac,s.nc5); hu5=np.unique(key(S[:,:5]),return_index=True)[1]; rh5=np.zeros(s.nh5); np.add.at(rh5,s.h5[hu5],s.nfac[S[hu5,:5].max(1)])
        s.c2h5=np.zeros(s.nc5,int); s.c2h5[s.c5]=s.h5; s.ratio5=r5/rh5[s.c2h5]; s.W5=csr_matrix((s.sfr,(s.c5,s.so)),shape=(s.nc5,s.ns)); s.W5.sum_duplicates(); s.Hd5=csr_matrix((s.sfr,(s.h5,s.so)),shape=(s.nh5,s.ns))
        # corner classes (centre; three orthogonal neighbours)
        cid=lambda X: np.min([key(canon(X[:,[0]+list(p)])) for p in itertools.permutations((1,2,3))],axis=0)
        s.uc=np.unique(cid(patterns(4,m))); s.ncor=len(s.uc); s.corC=np.zeros((s.ncor,s.no))
        for i in range(8):
            nb=[j for j in range(8) if DV[i,j]==1]; s.corC+=csr_matrix((s.fr/8,(np.searchsorted(s.uc,cid(C[:,[i]+nb])),s.orb)),shape=(s.ncor,s.no)).toarray()
        s.corid=[np.searchsorted(s.uc,cid(s.X[:,[0]+[1+a for a in tr]])) for tr in itertools.product(*AX)]
        s.fam=[]; s._families(std)
    def _add(s,kind,name,ia,ib,ent,val,n,bases,nq): # quadratic form sum over entries: mass_ent * exp(-beta nq) * val * v[ia] v[ib]
        for U in bases: s.fam.append(dict(kind=kind,name=name,ia=ia,ib=ib,ent=ent,val=val,U=U,nq=nq))
    def _families(s,std):
        q=s.q; C=s.C; F=[(a,b) for a in (0,1) for b in (0,1)]; L=[IV[(0,)+f] for f in F]; R=[IV[(1,)+f] for f in F]
        cl,cr=canon(C[:,L]),canon(C[:,R]); F4=patterns(4,q-1); k4=key(F4); o=np.argsort(k4); F4=F4[o]; k4=k4[o]; fa=np.searchsorted(k4,key(cl)); fb=np.searchsorted(k4,key(cr)); nq=(C[:,L]==C[:,R]).sum(1)
        D4=[]
        for pm in ((0,1),(1,0)):
            for fl in itertools.product((0,1),repeat=2):
                site=[F.index(tuple(f[pm[i]]^fl[i] for i in range(2))) for f in F]; g=np.zeros((2,2)); g[0][pm[0]]=1-2*fl[0]; g[1][pm[1]]=1-2*fl[1]; D4.append((site,g))
        perms=[(np.searchsorted(k4,key(canon(F4[:,si]))),g) for si,g in D4]
        s._add('c','face',fa,fb,np.arange(len(C)),np.ones(len(C)),len(F4),irreps(perms,len(F4)),nq)
        if std:
            idx={}
            for a in range(len(F4)):
                for j in range(1,F4[a].max()+1): idx[(a,j)]=len(idx)
            T=np.full((len(F4),5),-1)
            for (a,j),v in idx.items(): T[a,j]=v
            perms=[]
            for si,g in D4:
                pp=np.zeros(len(idx),int)
                for (a,j),v in idx.items():
                    X=F4[a][si]; Y=canon(X[None])[0]; pos=int(np.nonzero(X==j)[0][0]); pp[v]=T[np.searchsorted(k4,key(Y[None]))[0],Y[pos]]
                perms.append((pp,g))
            def lab(ch,X):
                out=np.zeros((len(C),5),int)
                for z in range(4): out[np.arange(len(C)),ch[:,z]]=X[:,z]
                return out
            Ka,Kb=lab(cl,C[:,L]),lab(cr,C[:,R]); A=[]
            for i in range(1,5):
                for j in range(1,5):
                    c=np.nonzero((cl.max(1)>=i)&(cr.max(1)>=j))[0]; A.append((T[fa[c],i],T[fb[c],j],c,(Ka[c,i]==Kb[c,j])-1/(q-1.)))
            ia,ib,en,va=[np.concatenate([a[k] for a in A]) for k in range(4)]; s._add('c','facestd',ia,ib,en,va,len(idx),irreps(perms,len(idx)),nq[en])
        # site plane x1=x2 of the cube
        pl=[IV[z] for z in ((0,0,0),(0,0,1),(1,1,0),(1,1,1))]; le=[IV[(1,0,0)],IV[(1,0,1)]]; ri=[IV[(0,1,0)],IV[(0,1,1)]]
        s._plane('c','diag',C,np.arange(len(C)),pl,le,ri,[[1,0,3,2],[2,3,0,1]],std)
        X=s.X; e=np.arange(len(X))
        s._plane('s','star0',X,e,[0,3,4,5,6],[1],[2],[[0,2,1,3,4],[0,3,4,1,2]],std)
        s._plane('s','star12',X,e,[0,5,6],[1,4],[3,2],[[0,2,1]],std)
    def _plane(s,kind,name,X,ent,pl,le,ri,gens,std):
        q=s.q; P=canon(X[:,pl]); kp=key(P); u=np.unique(kp); up=P[np.unique(kp,return_index=True)[1]]; lab=np.arange(len(u))
        for _ in range(4):
            for g in gens: k2=np.searchsorted(u,key(canon(up[:,g]))); lab=np.minimum(lab,lab[k2])
        kl,kr=key(canon(X[:,pl+le])),key(canon(X[:,pl+ri])); pid=np.searchsorted(u,kp); nus=P.max(1)
        for b in np.unique(lab):
            c=np.nonzero(pid==b)[0]; ks=np.unique(np.concatenate([kl[c],kr[c]])); ia,ib=np.searchsorted(ks,kl[c]),np.searchsorted(ks,kr[c]); n=len(ks)
            s._add(kind,name,ia,ib,ent[c],np.ones(len(c)),n,[np.eye(n)],np.zeros(len(c),int))
            N=q-1-up[b].max()
            if std and N>=2:
                # new colours on each side: index (key, colour class) in order of appearance
                def news(side): # list of (rows, first position) of new colours
                    out=[]; Y=X[c][:,side]; Q=X[c][:,pl]
                    for z in range(len(side)):
                        nw=(Y[:,z]>0)&~(Q==Y[:,[z]]).any(1)
                        for z2 in range(z): nw&=Y[:,z2]!=Y[:,z]
                        out.append(np.where(nw,Y[:,z],-1))
                    return out
                nl,nr=news(le),news(ri); A=[]
                for i,x in enumerate(nl):
                    for j,y in enumerate(nr):
                        o=np.nonzero((x>0)&(y>0))[0]; A.append((ia[o]*2+i,ib[o]*2+j,c[o],(x[o]==y[o])-1./N))
                ja,jb,en,va=[np.concatenate([a[k] for a in A]) for k in range(4)]
                if len(ja)==0: continue
                uu=np.unique(np.concatenate([ja,jb])); s._add(kind,name+'std',np.searchsorted(uu,ja),np.searchsorted(uu,jb),ent[en],va,len(uu),[np.eye(len(uu))],np.zeros(len(en),int))
    def pi(s,w): z=s.emu*(1+w)**s.en; return z/np.bincount(s.ei,z)[s.ei]
    def logz(s,w): return np.log(np.bincount(s.ei,s.emu*(1+w)**s.en))
    def psi(s,w): c=(s.q-1)/(w*(w+s.q)); k=(1+c)/(1+w); return c*s.e11+(1+c)*s.mix+k/(1+w)*s.es+k*s.ed
    def fmat(s,f,w): # matrix npair x (no or ns): symmetric entries (p<=r) of U^T M U
        U=f['U']; k=U.shape[1]; iu=[(p,r) for r in range(k) for p in range(r+1)]; A=U[f['ia']]; B=U[f['ib']]
        if f['kind']=='c': ww=f['val']*(1+w)**(-f['nq'].astype(float))*s.fr[f['ent']]; o=s.orb[f['ent']]; n=s.no
        else: ww=f['val']*s.pi(w)[f['ent']]*s.sfr[s.ei[f['ent']]]; o=s.so[s.ei[f['ent']]]; n=s.ns
        agg=csr_matrix((np.ones(len(o)),(o,np.arange(len(o)))),shape=(n,len(o)))
        p,r=np.array(iu).T; out=[]
        for z in range(0,len(p),40): out.append((agg@(ww[:,None]*(A[:,p[z:z+40]]*B[:,r[z:z+40]]+A[:,r[z:z+40]]*B[:,p[z:z+40]])/2)).T)
        return np.vstack(out),p,r
    def cornerS(s,w):
        A=np.zeros((s.ncor,s.ns)); pw=s.pi(w)*s.sfr[s.ei]/8
        for c in s.corid: A+=csr_matrix((pw,(c,s.so[s.ei])),shape=A.shape).toarray()
        return A
_P={}
def plow(q,w):       # log Z(R+0)/Z(R), the polynomials come from program 3
    if q not in _P: _P[q]=past_region(q,6)
    a,b=_P[q]; return float(np.log(sum(float(c)*w**i for i,c in enumerate(b))/sum(float(c)*w**i for i,c in enumerate(a))))
w0f=lambda q: -q/2+np.sqrt(q*q/4+6*J0*(q-1))
def solve(M,w,t,use=('face','facestd','diag','diagstd','star0','star0std','star12','star12std'),star=True,octa=True,verbose=False,F=FM,maxit=100,cap=3.0):
    """maximise tau <= H(corner|7)+3 beta E, tau <= (H(octahedron)+<log z>)/2. returns dict with value, primal and dual"""
    beta=np.log(1+w); no,ns,nc,n5=M.no,M.ns,M.nc,M.nc5; oc=octa and star; nv=no+ns+nc+(n5 if oc else 0)+1; it=nv-1
    Z=lambda r,c: csr_matrix((r,c)); emb=lambda A=None,B=None,C=None,D=None,T=None,r=None: hstack([csr_matrix(A) if A is not None else Z(r,no),csr_matrix(B) if B is not None else Z(r,ns),csr_matrix(C) if C is not None else Z(r,nc)]+([csr_matrix(D) if D is not None else Z(r,n5)] if oc else [])+[csr_matrix(T) if T is not None else Z(r,1)]).tocsr()
    eq=[emb(np.ones((1,no)),r=1),emb(None,np.ones((1,ns)),r=1),emb(M.TH[None],r=1)]; be=[1,1,t]
    if star: eq.append(emb(M.corC,-M.cornerS(w),r=M.ncor)); be+=[0]*M.ncor
    psi=M.psi(max(w,.5)); FJ=F@J; sc=np.abs(F).sum(1)
    IRc=(FJ[:,None]*psi[None]-F[:,:4]@M.P+(F.sum(1)*t*t)[:,None])/sc[:,None]; IRs=-F[:,4:5]*M.P200[None]/sc[:,None]
    if not star: ok=F[:,4]==0; IRc=IRc[ok]; IRs=IRs[ok]
    nn=[emb(None,None,None,None,np.array([[-1.]]),r=1)+emb(3*beta*M.E1[None],None,np.ones((1,nc)),r=1)]
    if oc: nn.append(emb(None,M.toS(M.logz(w))[None]/2,None,np.full((1,n5),.5),np.array([[-1.]]),r=1))
    nn+=[emb(IRc,IRs,r=len(IRc)),hstack([csr_matrix((np.ones(no+ns),(np.arange(no+ns),np.arange(no+ns))),shape=(no+ns,no+ns)),Z(no+ns,nv-no-ns)]).tocsr()]
    n1=sum(a.shape[0] for a in nn)
    I=csr_matrix((np.ones(nc),(np.arange(nc),np.arange(nc))),shape=(nc,nc)); R=csr_matrix((M.ratio,(np.arange(nc),M.c2h)),shape=(nc,M.nh))@M.Hd
    ex=vstack([emb(None,None,I,r=nc),emb(M.W,r=nc),emb(R,r=nc)]).tocsr()[np.arange(3*nc).reshape(3,nc).T.ravel()]; cones=[clarabel.ZeroConeT(len(be)),clarabel.NonnegativeConeT(n1)]+[clarabel.ExponentialConeT()]*nc
    rows=[vstack(eq),-vstack(nn),-ex]; b=[np.array(be,float),np.zeros(n1+3*nc)]
    if oc:
        I=csr_matrix((np.ones(n5),(np.arange(n5),np.arange(n5))),shape=(n5,n5)); R=csr_matrix((M.ratio5,(np.arange(n5),M.c2h5)),shape=(n5,M.nh5))@M.Hd5
        ex=vstack([emb(None,None,None,I,r=n5),emb(None,M.W5,r=n5),emb(None,R,r=n5)]).tocsr()[np.arange(3*n5).reshape(3,n5).T.ravel()]; rows.append(-ex); b.append(np.zeros(3*n5)); cones+=[clarabel.ExponentialConeT()]*n5
    bl=[]
    for fi,f in enumerate(M.fam):
        if f['name'] not in use or (f['kind']=='s' and not star): continue
        A,p,r=M.fmat(f,w); k=f['U'].shape[1]; dg=np.sqrt(np.abs(A[p==r]).max(1)+1e-9); D=1/dg; A=A*(D[p]*D[r]*np.where(p==r,1,2**.5))[:,None]; bl.append((fi,k,D))
        A=csr_matrix(np.where(abs(A)>1e-14,A,0)); rows.append(-(emb(A,r=A.shape[0]) if f['kind']=='c' else emb(None,A,r=A.shape[0]))); b.append(np.zeros(A.shape[0])); cones.append(clarabel.PSDTriangleConeT(k))
    nextra=0
    A=vstack(rows).tolil(); lo=len(be)+(2 if oc else 1); A=A.tocsr(); sl=np.zeros(A.shape[0]); sl[lo:lo+len(IRc)]=-1; pos_=csr_matrix(([-1.],([0],[nv])),shape=(1,nv+1)); nz_=len(be)+n1
    A=hstack([A,csr_matrix(sl[:,None])]).tocsr(); A=vstack([A[:nz_],pos_,A[nz_:]]).tocsc(); b=np.concatenate(b); b=np.insert(b,nz_,0.); cones[1]=clarabel.NonnegativeConeT(n1+1); nv+=1; c=np.zeros(nv); c[it]=-1; c[nv-1]=cap
    st=clarabel.DefaultSettings(); st.verbose=verbose; st.max_iter=maxit; st.tol_gap_abs=1e-7; st.tol_gap_rel=1e-7; st.tol_feas=1e-7
    try: st.max_threads=2
    except Exception: pass
    so=clarabel.DefaultSolver(csc_matrix((nv,nv)),c,A,b,cones,st).solve(); x=np.array(so.x); z=np.array(so.z)
    pos=len(be); d=dict(status=str(so.status),val=x[it],mu=x[:no],nu=x[no:no+ns],lev=-z[2],cor=z[3:pos],w=w,t=t)
    d['h']=z[pos]; j=pos+1
    if oc: d['h2']=z[j]; j+=1
    d['ir']=np.zeros(len(F)); d['ir'][np.arange(len(F)) if star else np.nonzero(ok)[0]]=z[j:j+len(IRc)]/(sc if star else sc[ok]); j=pos+n1+1+3*nc+(3*n5 if oc else 0); d['psd']=[]
    for fi,k,D in bl:
        m=k*(k+1)//2; y=z[j:j+m]; j+=m; Zm=np.zeros((k,k)); r_,p_=np.tril_indices(k); Zm[p_,r_]=y/np.where(p_==r_,1,2**.5); Zm=Zm+np.triu(Zm,1).T; Zm=D[:,None]*Zm*D[None]; ev,U=np.linalg.eigh(Zm); keep=ev>1e-9; d['psd'].append((fi,(M.fam[fi]['U']@U[:,keep])*np.sqrt(ev[keep])))
    d['slack']=x[-1]; d['E']=M.E1@d['mu']; d['C']=psi@d['mu']; d['it']=so.iterations; return d
q=int(sys.argv[1]); a0,a1=float(sys.argv[2]),float(sys.argv[3]); out=sys.argv[4]; cap=float(sys.argv[5]); safe=float(sys.argv[6])
lvl=.5; M=Model(q,std=False); w0=w0f(q); USE=('diag','star0'); t0=time.time(); C=M.C; h7=M.h7; nh7=h7.max()+1; E=M.X; FA0=FM.sum(1)
dig=lambda k,n: ''.join(str((int(k)//9**(n-1-i))%9) for i in range(n))
def keysof(cols,X): return key(canon(X[:,cols]))
pl=[IV[z] for z in ((0,0,0),(0,0,1),(1,1,0),(1,1,1))]; DL=key(canon(C[:,pl+[IV[(1,0,0)],IV[(1,0,1)]]])); DR=key(canon(C[:,pl+[IV[(0,1,0)],IV[(0,1,1)]]])); SL=key(canon(E[:,[0,3,4,5,6,1]])); SR=key(canon(E[:,[0,3,4,5,6,2]]))
# symmetrised entries of the star: orbit of (centre, shell) under the 48 symmetries
G7=[[0]+[1+a for a in g] for g in G6]; ke=np.min([key(canon(E[:,g])) for g in G7],axis=0); _,eo=np.unique(ke,return_inverse=True); ne=eo.max()+1; ew=M.emu*M.sfac[M.ei]; ewo=np.bincount(eo,ew)
def star(cor,xF,SF,b1,b2):
    ph=np.zeros(len(E)); 
    for c in M.corid: ph+=cor[c]/8
    for f in SF: ph+=np.array([f.get(int(k),0.) for k in SL])*np.array([f.get(int(k),0.) for k in SR])
    ph=(np.bincount(eo,ph*ew)/ewo)[eo]; ref=ph[M.ec==0]          # reference: centre has colour 0 (entry order: c=0 first, one per shell)
    D=ph-ref[M.ei]; lo=np.zeros(len(E)); hi=np.zeros(len(E)); nmx=np.zeros((len(M.S),q+1))
    for b,arr in ((b1,0),(b2,1)): pass
    s1=np.zeros(len(E)); s2=np.zeros(len(E)); ordr=np.argsort(M.ei,kind='stable'); st=np.searchsorted(M.ei[ordr],np.arange(len(M.S)+1))
    for i in range(len(M.S)):
        e=ordr[st[i]:st[i+1]]; d=M.en[e][None,:]-M.en[e][:,None]; g=M.emu[e][None,:]; s1[e]=(g*np.exp(np.maximum(d*b1,d*b2))).sum(1); s2[e]=(g*np.exp(np.minimum(d*b1,d*b2))).sum(1)
    lo=M.emu/s1; hi=M.emu/s2; v=np.bincount(M.ei,np.maximum(D*lo,D*hi))+ref-M.P200s*(xF@FM[:,4]); return v.max()
M.P200s=((M.S[:,[0,2,4]]==0)&(M.S[:,[1,3,5]]==0)).mean(1); 
def Ub(z,xF,cor,DF,w1,b2):
    U=3*b2*M.E1+z*(M.TH-lvl)-cor@M.corC+xF@(-FM[:,:4]@M.P+FA0[:,None]*lvl**2)
    if xF.any(): U=U+(xF@(FM@J))*M.psi(w1)
    for f in DF: U=U+M.toO(np.array([f.get(int(k),0.) for k in DL])*np.array([f.get(int(k),0.) for k in DR]))
    return U
def bnd(U,y): L=y[M.orb]-np.log(np.bincount(h7,M.s8*np.exp(y[M.orb])))[h7]; G=U-M.toO(L); return np.log(np.bincount(h7,M.s8*np.exp(np.minimum(L+G[M.orb],50))).max()),G
def inner(U,y,it=3000,tol=2e-6):
    yo=y.copy(); tk=1; best=9; vb=-9
    for t in range(it):
        tn=(1+np.sqrt(1+4*tk*tk))/2; z=y+(tk-1)/tn*(y-yo); z=np.maximum(z-z.max(),-45); yo=y; tk=tn; c,G=bnd(U,z); p=M.raw*np.exp(z); v=p@G/p.sum()
        if c<best: best=c; yb=z
        if v<vb-1e-10: tk=1; 
        vb=v; y=z+G-v
        if best-v<tol: break
    return best,yb
famname=[f['name'] for f in M.fam]
def funcs(d,name,L_,X):
    res=[]
    for fi,Vv in d['psd']:
        f=M.fam[fi]
        if f['name']!=name: continue
        # key of each index
        kk=np.zeros(f['U'].shape[0],np.int64); kk[f['ia']]=(DL if name=='diag' else SL)[f['ent']]; kk[f['ib']]=(DR if name=='diag' else SR)[f['ent']]
        for c in range(Vv.shape[1]):
            v=np.round(Vv[:,c],5); 
            if np.abs(v).max()> 1e-3: res.append({int(k):x for k,x in zip(kk,v) if x})
    return res
pp=lambda w: plow(q,w); fh=open(out,'w'); names=[dig(np.min(key(C[M.orb==o])),8) for o in range(M.no)]
fh.write('q %d level 1/2\nF '%q+' '.join('%s:%s'%(a,b) for a,b in FL)+'\nR '+' '.join(names)+'\n'); w=a0; n=0; mm=9; y=None; step=None
print('START',time.ctime(),'q',q,'from',a0,'to',a1,'w0',w0,flush=True)
while w<a1:
    ws=max(w,1e-4); full=ws>.92*w0; ir=ws>.8*w0
    # solve in the expected middle of the interval
    wt=ws+(step or 0)*.5; d=solve(M,wt,lvl,use=USE if full else (),star=full,octa=False,**(dict(cap=cap) if ir else dict(cap=1e-6,F=np.array([[1.,0,0,0,0]]))))
    z=round(float(d['lev']),6); xF=(np.maximum(np.round(d["ir"],6),0.) if ir else np.zeros(len(FL))); xF[xF<3e-6]=0; cor=np.round(d['cor'],6) if full else np.zeros(M.ncor); DF=funcs(d,'diag',0,0) if full else []; SF=funcs(d,'star0',0,0) if full else []
    y=np.log(np.maximum(d['mu'],1e-14)/M.raw); y-=y.max(); pl_=pp(w) if w>0 else np.log(q)
    def total(w2,y,it): 
        U=Ub(z,xF,cor,DF,w,np.log(1+w2)); c,y2=inner(U,y,it); return c+(star(cor,xF,SF,np.log(1+w),np.log(1+w2)) if full else 0.),y2
    c0,y=total(w,y,3000); m0=pl_-c0; mm=min(mm,m0)
    if m0<safe*1.3: print('RESULT FAIL at w %.6f f %.5f margin %.6f'%(w,w/w0,m0),d['status'],flush=True); break
    g=step or (.0005 if full else .05); lo=0.; lo_y=y; cg,yg=total(w+g,y,300); sl=max((cg-c0)/g,.3); g=(m0-safe)/sl*.98
    for _ in range(12):
        cg,yg=total(w+g,y,500)
        if pl_-cg>safe: lo=g; lo_y=yg; break
        g*=max(.5,min(.96,(m0-safe)/(cg-c0)*.985))
    w2=np.floor((w+lo)*1e7)/1e7; yy=np.round(lo_y,5); 
    U=Ub(z,xF,cor,DF,w,np.log(1+w2)); chk=bnd(U,yy)[0]+(star(cor,xF,SF,np.log(1+w),np.log(1+w2)) if full else 0.)
    fh.write('I %.7f %.7f %.6f\n'%(w,w2,z)+'X '+' '.join('%.6f'%x for x in xF)+'\nK '+' '.join('%s:%.6f'%(dig(k,4),c) for k,c in zip(M.uc,cor))+'\n')
    for nm,FF in (('D',DF),('S',SF)):
        fh.write('%s %d\n'%(nm,len(FF)))
        for f in FF: fh.write(' '.join('%s:%.5f'%(dig(k,6),x) for k,x in f.items())+'\n')
    fh.write('Y '+' '.join('%.5f'%v for v in yy)+'\n'); fh.flush(); n+=1
    print('int',n,'w %.6f f %.5f'%(w,w/w0),d['status'],'margin at left end %.6f'%m0,'sdp %.6f'%(pp(round(wt,9))-d['val']),'width %.6f'%(w2-w),'left %.6f'%(pl_-chk),'nD %d nS %d'%(len(DF),len(SF)),'%.0fs'%(time.time()-t0),flush=True)
    step=min(w2-w,.02); w=w2
    if n>900: break
else: print('END mark',flush=True)
print('RESULT q',q,'intervals',n,'reached w %.6f of %.6f'%(w,a1),'smallest left-end margin %.6f'%mm,time.ctime(),flush=True)
