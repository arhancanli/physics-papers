"""Numerical renormalisation (blocks of charge and spin), half chain t_0=1, E_F=0, density of states sqrt(4-e^2)/(2 pi).
Prints T_* (largest T with T chi_loc = 1/8), chi_loc at low temperature (from a small field on the impurity) and h_* (field with moment 1/8).
Grid ratio 3, about 260 kept states. Floating point; the grid is a further approximation."""
import numpy as np, mpmath as mp, resource, sys
mp.mp.dps=60
def guard():
    m=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6
    if m>95: print("STOP memory",m); sys.exit(3)
    return m
Lam=3.0; D=2.0
def wilson(N):
    L=mp.mpf(Lam); W=lambda a,b:(lambda F:F(b)-F(a))(lambda e:(e*mp.sqrt(4-e*e)/2+2*mp.asin(e/2))/(2*mp.pi)); E1=lambda a,b:((4-a*a)**mp.mpf(1.5)-(4-b*b)**mp.mpf(1.5))/(6*mp.pi)
    es,v=[],[]
    for n in range(N+14):
        a,b=2*L**(-n-1),2*L**(-n); w=W(a,b); e=E1(a,b)/w
        es+= [e,-e]; v+=[mp.sqrt(w)]*2
    nn=mp.sqrt(mp.fsum(x*x for x in v)); v=[x/nn for x in v]; V=[v]; t=[]
    for k in range(N):   # symmetric band: all alpha = 0
        z=[e*x for e,x in zip(es,V[-1])]
        for u in V[::-1]:
            c=mp.fsum(a*b for a,b in zip(z,u)); z=[a-c*b for a,b in zip(z,u)]
        b=mp.sqrt(mp.fsum(x*x for x in z)); t.append(float(b)); V.append([x/b for x in z])
    return t
T=wilson(46)
# site basis: 0, up, dn, updn ; charge 0,1,1,2 ; 2sz 0,1,-1,0 ; a_up, a_dn matrices (up before dn)
au=np.zeros((4,4));au[0,1]=1;au[2,3]=1; ad=np.zeros((4,4));ad[0,2]=1;ad[1,3]=-1; P=np.diag([1,-1,-1,1.]); q4=[0,1,1,2]; s4=[0,1,-1,0]
def run(J,keep=260,N=44,h=0.0):
    # impurity + site 0
    Sz=np.diag([.5,-.5]);Sp=np.array([[0,1.],[0,0]]); szel=np.diag([0,.5,-.5,0]); sp=au.T@ad
    H=J*(np.kron(Sz,szel)+0.5*(np.kron(Sp,sp.T)+np.kron(Sp.T,sp)))-h*np.kron(Sz,np.eye(4)); lab=[(q4[c],s4[c]+(1 if i==0 else -1)) for i in range(2) for c in range(4)]
    blocks={}
    for i,l in enumerate(lab): blocks.setdefault(l,[]).append(i)
    AU=np.kron(np.eye(2),au);AD=np.kron(np.eye(2),ad);SZ=np.kron(Sz,np.eye(4))
    st={}
    for l,ix in blocks.items():
        e,v=np.linalg.eigh(H[np.ix_(ix,ix)]); st[l]=(e,v,ix)
    E={l:x[0] for l,x in st.items()}
    red=lambda O,dq,ds:{l:st[(l[0]+dq,l[1]+ds)][1].T@O[np.ix_(st[(l[0]+dq,l[1]+ds)][2],st[l][2])]@st[l][1] for l in st if (l[0]+dq,l[1]+ds) in st}
    U,Dn,S=red(AU,-1,-1),red(AD,-1,1),red(SZ,0,0); res=[]; scale=1.0
    for n in range(N):
        t=T[n]
        # new blocks: old state l with site c (energies in absolute units, relative to the old ground state)
        new={}
        for l in E:
            for c in range(4): new.setdefault((l[0]+q4[c],l[1]+s4[c]),[]).append((l,c))
        En,Vn,pos={}, {}, {}
        for L_,lst in new.items():
            off=np.cumsum([0]+[len(E[l]) for l,_ in lst]); H=np.zeros((off[-1],)*2)
            for i,(l,c) in enumerate(lst):
                H[range(off[i],off[i+1]),range(off[i],off[i+1])]=E[l]
                for k,(m,d) in enumerate(lst):
                    # -t (a*_old a_new + h.c.): a_new acts with sign (-1)^{Q_old}; term -t a*_new a_old : m,d -> l,c
                    for O,a in ((U,au),(Dn,ad)):
                        if a[d,c]!=0 and m in O and O[m].shape[0]==len(E[l]) and (l==(m[0]-1,m[1]+(-1 if O is U else 1))):
                            x=-t*a[d,c]*O[m]*(-1)**(m[0]-1)
                            H[off[i]:off[i+1],off[k]:off[k+1]]+=x; H[off[k]:off[k+1],off[i]:off[i+1]]+=x.T
            En[L_],Vn[L_]=np.linalg.eigh(H); pos[L_]=(lst,off)
        e0=min(e[0] for e in En.values()); ae=np.sort(np.concatenate([e-e0 for e in En.values()]))
        # S^z in the new basis (full), thermodynamics
        Tn=0.6*t; Z=0.0; chi=0.0; mom=0.0; Sn={}
        for L_,(lst,off) in pos.items():
            v=Vn[L_]; M=np.zeros((off[-1],)*2)
            for i,(l,c) in enumerate(lst): M[off[i]:off[i+1],off[i]:off[i+1]]=S[l]
            M=v.T@M@v; e=En[L_]-e0; p=np.exp(-e/Tn); Z+=p.sum(); mom+=(p*np.diag(M)).sum(); de=e[:,None]-e[None,:]; dp=p[None,:]-p[:,None]
            with np.errstate(divide='ignore',invalid='ignore'): K=np.where(np.abs(de)<1e-9*Tn,(p[None,:]/Tn),dp/de)
            chi+=(M*M*K).sum(); Sn[L_]=M
        res.append((Tn,chi/Z,mom/Z))
        cut=ae[min(keep,len(ae)-1)]*(1+1e-7); kp={l:int((En[l]-e0<=cut).sum()) for l in En}
        nE={l:En[l][:k]-e0 for l,k in kp.items() if k}
        def newop(a,dq,ds):
            O={}
            for l in nE:
                m=(l[0]+dq,l[1]+ds)
                if m not in nE: continue
                X=np.zeros((pos[m][1][-1],kp[l]))
                for i,(lo,c) in enumerate(pos[l][0]):
                    for k,(mo,d) in enumerate(pos[m][0]):
                        if mo==lo and a[d,c]!=0: X[pos[m][1][k]:pos[m][1][k+1]]+=a[d,c]*(-1)**lo[0]*Vn[l][pos[l][1][i]:pos[l][1][i+1],:kp[l]]
                O[l]=Vn[m][:,:kp[m]].T@X
            return O
        # a_new carries (-1)^{Q_old}; the sign in H is then already contained: use bare matrices with that sign
        U,Dn=newop(au,-1,-1),newop(ad,-1,1); S={l:Sn[l][:kp[l],:kp[l]] for l in nE}; E=nE
        if Tn<1e-19: break
    guard(); return res
def crossing(r):
    g=[(np.sqrt(a[0]*b[0]),0.5*(a[0]*a[1]+b[0]*b[1])) for a,b in zip(r,r[1:])]
    for (t1,x1),(t2,x2) in zip(g,g[1:]):
        if x1>=.125>x2: return np.exp(np.log(t1)+(np.log(t2)-np.log(t1))*(x1-.125)/(x1-x2)),g
    return np.nan,g
if __name__=="__main__":
    r=run(0.0,keep=150,N=14); print("control J=0, T chi_loc:",[round(float(a*b),6) for a,b,_ in r][::4])
    r=run(-0.6,N=30); print("control J=-0.6, T chi_loc:",[round(float(a*b),4) for a,b,_ in r][3::5])
    last=None
    for J in (0.25,0.3,0.35,0.4,0.5,0.65,0.8,1.0):
        r=run(J); ts,g=crossing(r); mo=[]
        for x in (0.01,0.1,0.3,1,3,10):
            q=run(J,h=x*ts,N=int(min(44,2+2*np.log(300/(0.01*ts))/np.log(Lam)))); mo.append(0.5*(q[-1][2]+q[-2][2]))
        c0=mo[0]/(0.01*ts); hs=np.exp(np.interp(.125,mo,np.log(np.array((0.01,0.1,0.3,1,3,10))*ts)))
        s="" if last is None else f" slope {(np.log(1/ts)-last[1])/(1/J-last[0]):.3f}"
        print(f"{J:5.2f} T*={ts:.3e} Jln(1/T*)={J*np.log(1/ts):6.3f}{s} | chi0={c0:.3e} J ln chi0={J*np.log(c0):6.3f} T*chi0={ts*c0:.3f} | h*={hs:.2e} h*/T*={hs/ts:.2f} | M at h/T*=.01,.1,.3,1,3,10: "+" ".join(f"{m:.4f}" for m in mo),flush=True); last=(1/J,np.log(1/ts))
    guard(); print("RESULT OK, memory below 95 MB")
