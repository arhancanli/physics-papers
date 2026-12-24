# Program 1 for whole intervals of x, stage 1: one node. The surface S_x of the cell is the polynomial in x through the node shapes; at a node: shape (polished, exact dyadic numbers),
# enclosures of the TRUE functions residual, U, mu, energy density, h, h', (1-h^2)/(h(1-t^2)), S[1], mu S[s_k] as polynomials in t with total errors (potential errors included), ranges.
# usage: xnode.py NODESPEC.json OUTFOLDER   (spec: x = [mantissa, exponent], K, M, Np, cf, dU, L0, Ls, lam0)  -> OUT/NAME.json (shape), OUT/NAME.pkl
import sys,os,pickle,json,math,time,resource; HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,HERE)
from rig import *
T00=[time.time()]; fl_=lambda a: float(a.mid()) if isinstance(a,arb) else float(a)
def P(*a): print(*a,'[%.0f s]'%(time.time()-T00[0]),flush=True)
def mx(*a): return max(a,key=lambda v: float(up(v).mid()))
def mn(*a): return min(a,key=lambda v: float(v.lower().mid()))
def lo(a): return arb(a.lower())
def dsup(f,h,q,r):   # sup |f'| on |s|<=h for a Taylor model (Cauchy)
    S=arb(0); p=arb(1)
    for k in range(1,min(J,f.s.length())): S+=k*abs(f.s[k])*p; p*=h
    q=arb(q); T=(q**(J-1))*(J-(J-1)*q)/(1-q)**2; return up(S+abs(f.d)*T/arb(r))
RSS=lambda: resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3)
def guard(where):   # memory limit in MB from the environment (0 = none)
    m=float(os.environ.get('MEMMAX','0'))
    if m and RSS()>m: print('MEMORY LIMIT reached at',where,'%.0f MB'%RSS(),flush=True); sys.exit(9)
class Surf1(Surf):   # as Surf.nodes and Surf.fit, but one azimuthal number at a time and nothing kept (small memory)
    def quad(s,Np): s.Np=Np; s.tw=[arb.legendre_p_root(2*Np,k,True) for k in range(Np)]; s.gn=[s.at(t) for t,w in s.tw]; s.fr=s.um=0.
    def fitm(s,m,F0,F1):   # F0,F1: density rows (values/R^m at the nodes) of parity 0 and 1 ; returns the two fits and their traces. Normal equations summed node by node (nothing large is stored)
        Np=s.Np; g0=s.gn; one=arb(1); mI=mE=None
        for g in g0[::max(1,Np//24)]:
            B=s.basis(m,g,one); a=[abs(float(v.mid())) for v in B[0]]; e=[abs(v).mid() for v in B[2]]; mI=a if mI is None else [max(p,q) for p,q in zip(mI,a)]; mE=e if mE is None else [max(p,q) for p,q in zip(mE,e)]
        n=len(mI); sI=[arb(1/v) for v in mI]; sE=[(1/v).mid() for v in mE]; s.sc[m]=(sI,sE); out=[]; job=[(par,F,list(range(par,n,2))) for par,F in ((0,F0),(1,F1)) if F is not None]; NE=[arb_mat(2*len(ks),2*len(ks)) for _,_,ks in job]; RH=[arb_mat(2*len(ks),len(F)) for _,F,ks in job]
        def rows(i,ks,B): return [(B[0][k]*sI[k]).mid() for k in ks]+[(-B[2][k]*sE[k]).mid() for k in ks],[(B[1][k]*sI[k]).mid() for k in ks]+[(-B[3][k]*sE[k]).mid() for k in ks]
        for i,g in enumerate(g0):
            B=s.basis(m,g,one)
            for q,(par,F,ks) in enumerate(job): a=arb_mat(rows(i,ks,B)); NE[q]=(NE[q]+a.transpose()*a).mid(); RH[q]=(RH[q]+a.transpose()*arb_mat([[0]*len(F),[(4*PI*f[i]).mid() for f in F]])).mid()
        US=[NE[q].solve(RH[q],algorithm='approx').mid() for q in range(len(job))]; tr=[[[] for _ in F] for _,F,_ in job]
        for i,g in enumerate(g0):
            B=s.basis(m,g,one)
            for q,(par,F,ks) in enumerate(job):
                h=len(ks); d=arb_mat(rows(i,ks,B))*US[q]; s.fr=max(s.fr,max(abs(float(d[0,j])) for j in range(len(F))),max(abs(float(d[1,j]-4*PI*F[j][i])) for j in range(len(F)))); t_=arb_mat([[B[0][k]*sI[k] for k in ks]])*arb_mat([[US[q][a,j] for j in range(len(F))] for a in range(h)])
                for j in range(len(F)): tr[q][j].append(t_[0,j])
        for q,(par,F,ks) in enumerate(job): s.um=max(s.um,max(abs(float(US[q][i,j])) for i in range(2*len(ks)) for j in range(len(F)))); out.append((dict(m=m,par=par,ks=ks,U=US[q],nf=len(F)),tr[q]))
        return out
    def stream(s,q,hmax=0.08,hmin=1e-4,Gmax=18.):   # the intervals of Surf.cover one after the other
        a=0.0; last=None
        while a<1:
            h=hmax if last is None else min(hmax,last*1.6)
            while True:
                hh=min(h,(1-a)/2); hh=math.ldexp(math.ceil(math.ldexp(hh,40)),-40); c=a+hh
                try: g=s.tm(c,arb(hh)/arb(q)); ok=s.growth(g)<Gmax
                except ZeroDivisionError: ok=False
                if ok: break
                h*=.8
                if h<hmin: raise RuntimeError('cover %g'%a)
            yield c,hh,g
            last=hh; a=c+hh*(1-1e-9)
ST=lambda a: [str(v) for v in a.mid().man_exp()]; UN=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); UF=lambda a: math.nextafter(float(up(a).mid()),math.inf)*(1+1e-14)
SETS=lambda Ls:[(0,0,['xn','one']+[(0,l) for l in range(0,Ls+1,2)]),(0,1,['nz']+[(0,l) for l in range(1,Ls+1,2)]),(1,0,['nr']+[(1,l) for l in range(1,Ls+1,2)]),(1,1,[(1,l) for l in range(2,Ls+1,2)]),(2,0,[(2,2),(2,4)]),(2,1,[(2,3),(2,5)])]
def startfam(x,K,cut,deg=10):   # polynomial of degree deg in x (floating-point coefficients), the same for all cells: only the starting point of the polishing
    d=json.load(open(os.path.join(HERE,'..','data','start_family.json'))); u=(2*x-arb(repr(d['xa']))-arb(repr(d['xb'])))/(arb(repr(d['xb']))-arb(repr(d['xa']))); T=[arb(1),u]
    for k in range(1,deg): T.append(2*u*T[-1]-T[-2])
    co=lambda c,p: [sum((T[k]*arb(c[k][l]) for k in range(deg+1)),arb(0)).mid() if l%2==p and l<=cut else arb(0) for l in range(K+1)]
    return co(d['b'],0),co(d['z'],1)
def polish(s,x):
    import fl; from fl import Grid; volume=lambda S: (lambda I: PI*(I(arb(1))-I(arb(-1))))((S.pb*S.pb*arb_poly([1,0,-1])*S.pz.derivative()).integral())
    K,M,Np=s['K'],s['M'],s['Np']; N=2*Np; G=Grid(N,K); kap=15*x/(2*PI); Lp=yleg(0,K); bc,zc=startfam(x,K,s['cut']); LT=None; c=None; hist=[]
    for it in range(12):
        if it in (0,2):   # approximate inverse of the linearisation at the present shape (floating point)
            sh=fl.Shape(G,G.ev(np.array([float(q) for q in bc])),G.ev(np.array([float(q) for q in zc]))); sh.pot(); A,MM,Y,W=sh.form(0,float(kap.mid()),K-2); k=np.arange(0,Y.shape[1],2); A=A[np.ix_(k,k)]; Y=Y[:,k]; q=Y.T@(G.w*sh.b*sh.g); n=len(k)
            Ai=np.linalg.inv(np.block([[(A+A.T)/2,-q[:,None]],[q[None,:],np.zeros((1,1))]])); Op=-Ai[:n,:n]@Y.T*(G.w*sh.b*sh.g); half=(Op[:,Np:]+Op[:,:Np][:,::-1]); OpA=arb_mat([[arb(float(half[i,j])) for j in range(Np)] for i in range(n)])
        if c is None: c=round(s['cf']*(sum(float(a) for a in zc)-float(leg2mono(bc)(arb(0)).mid())),3)
        S=Surf1(bc,zc,c,M); f=(4*PI/3/volume(S)).root(3).mid(); bc=[(a*f).mid() for a in bc]; zc=[(a*f).mid() for a in zc]; S=Surf1(bc,zc,c,M); S.quad(Np); (_,(Sx,)),(_,(Sz,))=S.fitm(0,[[g.xn for g in S.gn]],[[g.nz for g in S.gn]]); (_,(Sr,)),=S.fitm(1,[[g.nr for g in S.gn]],None); v=[(Sx[i]-g.R2*g.b*Sr[i]-g.z*Sz[i])/2 for i,g in enumerate(S.gn)]; P('  it',it,'%.0f MB'%RSS()) if os.environ.get('VERB') else None; guard('polish'); h=[g.k1+g.k2+kap*v[i] for i,g in enumerate(S.gn)]; w=[S.tw[i][1]*g.mu for i,g in enumerate(S.gn)]; lam=(sum(a*b for a,b in zip(w,h))/sum(w)).mid(); r=[(a-lam).mid() for a in h]; res=max(abs(float(a)) for a in r); hist.append(res)
        if it==11 or res<1e-24 or (it>4 and res>.3*hist[-2]): break
        order=sorted(range(Np),key=lambda i: float(S.tw[i][0].mid())); co=OpA*arb_mat([[r[i]] for i in order])
        if LT is None: LT=arb_mat([[Lp[l](t) for l in range(K+1)] for t,_ in S.tw])
        cv=[arb(0)]*(K+1)
        for i,l in enumerate(k): cv[l]=co[i,0]
        ph=LT*arb_mat([[a] for a in cv]); W_=arb_mat([[2*S.tw[i][1]*ph[i,0]*(g.nr if e==0 else g.nz) for i,g in enumerate(S.gn)] for e in (0,1)])*LT
        for l in range(K+1):
            nr=(arb(2*l+1)/2).sqrt(); tgt=bc if l%2==0 else zc; tgt[l]=(tgt[l]+nr*W_[l%2,l]).mid()
    P('polish: residual at the nodes',' '.join('%.0e'%a for a in hist)); return S,bc,zc,lam,res
def trim(q): # shorter dyadic numbers (150 bits after the leading digit is enough)
    m,e=q.mid().man_exp(); m=int(m); e=int(e); s=max(0,m.bit_length()-200); return arb((m>>s))*arb(2)**(e+s) if s else q.mid()
def node(s,outdir):
    t0=time.time(); T00[0]=t0; x=UN(s['x']); kap=15*x/(2*PI); name=s['name']; Np=s['Np']; q=0.3; dU=s['dU']; L0=s['L0']; fj=os.path.join(outdir,name+'.json')
    if not os.path.exists(fj):
        S,bc,zc,lam,res=polish(s,x); bc=[trim(a) for a in bc]; zc=[trim(a) for a in zc]; lam=trim(lam)
        json.dump(dict(x=s['x'],xf=float(x),K=s['K'],M=s['M'],Np=Np,c=float(S.c.mid()),lam=ST(lam),b=[ST(a) for a in bc],z=[ST(a) for a in zc]),open(fj,'w'))
    d=json.load(open(fj)); assert d['x']==list(s['x']); bc=[UN(a) for a in d['b']]; zc=[UN(a) for a in d['z']]; lam=UN(d['lam']); S=Surf1(bc,zc,arb(repr(d['c'])).mid(),s['M']); S.quad(Np)
    pv=S.pb*S.pb*arb_poly([1,0,-1])*S.pz.derivative(); I=pv.integral(); dV=up(abs(PI*(I(arb(1))-I(arb(-1)))-4*PI/3)); P('node %s x %.9f volume defect %.1e'%(name,float(x),fl_(dV)))
    sets=SETS(s['Ls']); Y=[yleg(m,L0+1) for m in (0,1,2)]
    def dens(nms): return lambda g: [TM(arb_series([1],prec=J),acb(1)) if n=='one' else getattr(g,n) if isinstance(n,str) else tmpoly(Y[n[0]][n[1]-n[0]],g.c0,g.r0) for n in nms]
    fits=[];trn=[]
    dv_=lambda k: [[arb(1)]*Np if n=='one' else [getattr(g,n) for g in S.gn] if isinstance(n,str) else [Y[n[0]][n[1]-n[0]](t) for t,_ in S.tw] for n in sets[k][2]]
    for m in (0,1,2):
        for f,t in S.fitm(m,dv_(2*m),dv_(2*m+1)): fits.append(f); trn.append(t)
        guard('fit %d'%m)
    jj=[[[arb(0),arb(0)] for _ in f_['nf']*[0]] for f_ in fits]; ncov=0; DN=[dens(a[2]) for a in sets]
    pot=lambda b,z,R2,nr,nz,Sx,Sz,Sr: ((Sx-R2*b*Sr-z*Sz)/2,-(R2*nr*Sr+nz*Sz))
    VAL=dict(U=[],mu=[],en=[],h=[],h1=[],eh=[],S1=[]); fun=lambda g,v,dv: dict(U=g.mu*(g.k1*g.k1+g.k2*g.k2-kap*dv),mu=g.mu,en=g.mu*(g.x2*g.xn*(-4*PI/60)+(v*g.xn/3-g.x2*dv/6)/2),h=g.h,h1=g.h1,eh=g.eh)
    for a,g in enumerate(S.gn):
        v,dv=pot(g.b,g.z,g.R2,g.nr,g.nz,trn[0][0][a],trn[1][0][a],trn[2][0][a]); d=fun(g,v,dv); d['S1']=trn[0][1][a]
        for k_ in VAL: VAL[k_].append(d[k_])
    YY=yleg(0,dU+1); YV=[[YY[l](t) for t,_ in S.tw] for l in range(dU+2)]
    def proj(vals,par): return {l:(2*sum((w*vv*YV[l][a] for a,((_,w),vv) in enumerate(zip(S.tw,vals))),arb(0))).mid() for l in range(par,dU+par+1,2)}
    pol={k_:proj(VAL[k_],1 if k_=='h1' else 0) for k_ in VAL}; psi={(k,j):proj([trn[k][j][a]*g.mu for a,g in enumerate(S.gn)],sets[k][1]) for k in range(6) for j,n in enumerate(sets[k][2]) if not isinstance(n,str)}
    asp=lambda d: sum((YY[l]*c for l,c in d.items()),arb_poly([0])); PO={k_:asp(v) for k_,v in pol.items()}; PS={k_:asp(v) for k_,v in psi.items()}
    er={k_:arb(0) for k_ in list(PO)+list(PS)}; raw=arb(0); G={}
    def rec(k_,I): a,b=lo(I),up(I); G[k_]=(a,b) if k_ not in G else (mn(G[k_][0],a),mx(G[k_][1],b))
    u1=arb(0)
    for a,(c,hf_,g) in enumerate(S.stream(q)):
        ncov+=1; tm=[]
        for m in (0,1,2):
            r_,t_=S.certify(m,[(c,hf_,g)],q,fits[2*m:2*m+2],DN[2*m:2*m+2]); tm+=t_[0]
            for k in (0,1):
                for j,(j0,j1) in enumerate(r_[k]): jj[2*m+k][j]=[mx(jj[2*m+k][j][0],j0),mx(jj[2*m+k][j][1],j1)]
        guard('interval %d'%a); h=arb(hf_); tr=lambda k: tm[k]; v,dv=pot(g.b,g.z,g.R2,g.nr,g.nz,tr(0)[0],tr(1)[0],tr(2)[0]); d=fun(g,v,dv); d['S1']=tr(0)[1]; raw=mx(raw,(g.k1+g.k2+kap*v-lam).sup(h,q)); u1=mx(u1,tr(0)[1].sup(h,q))
        for k_ in PO: er[k_]=mx(er[k_],(d[k_]-tmpoly(PO[k_],g.c0,g.r0)).sup(h,q))
        for (k,j) in PS: er[k,j]=mx(er[k,j],(g.mu*tr(k)[j]-tmpoly(PS[k,j],g.c0,g.r0)).sup(h,q))
        rg=lambda f: f.rng(h,q); gr=rg(g.g); W=g.k1*g.k1+g.k2*g.k2-kap*dv
        for k_,v_ in dict(g=gr,k1=rg(g.k1),k2=rg(g.k2),K=rg(g.k1*g.k2),W=rg(W),U=rg(d['U']),mu=rg(g.mu),h=rg(g.h),x2=rg(g.x2),xn=rg(g.xn),rho2=rg(g.R2*g.b*g.b),z=rg(g.z),kp=mx(dsup(g.k1,h,q,g.r0),dsup(g.k2,h,q,g.r0))/lo(gr),t3=rg(g.R2*(g.b*g.b*W-g.h*arb('0.4')*12*arb(repr(s['lam0']))))-arb('0.6')*9,t3b=rg(g.R2*(g.b*g.b*W))-9).items(): rec(k_,v_)
    # total errors of the true functions at this node (inner limit: factor 2 = line count, proved for the whole cell in the join)
    j=jj[0][1]; assert bool(1-j[1]/(4*PI)>arb('0.5')),'jump too large'; Lam=up((u1+2*j[0])/(1-j[1]/(4*PI))); err=lambda a: up(2*a[0]+Lam/(4*PI)*a[1]); e_=[[err(a) for a in f] for f in jj]
    ev=up((e_[0][0]+G['rho2'][1].sqrt()*e_[2][0]+up(G['z'][1])*e_[1][0])/2); edv=up(e_[1][0]+e_[2][0]); mum=G['mu'][1]; x2m=G['x2'][1]
    tot={k_:up(er[k_]) for k_ in ('mu','h','h1','eh')}; tot.update(raw=up(raw+kap*ev),U=up(er['U']+mum*kap*edv),en=up(er['en']+mum*(ev*x2m.sqrt()/6+x2m*edv/12)),S1=up(er['S1']+e_[0][1])); tot.update({(k,j):up(er[k,j]+mum*e_[k][j]) for k,j in PS})
    o=dict(name=name,x=s['x'],bc=d and [ST(a) for a in bc],zc=[ST(a) for a in zc],lam=ST(lam),pol={k_:{l:ST(c) for l,c in v.items()} for k_,v in pol.items()},psi={k_:{l:ST(c) for l,c in v.items()} for k_,v in psi.items()},tot={k_:UF(v) for k_,v in tot.items()},G={k_:(-UF(-v[0]),UF(v[1])) for k_,v in G.items()},Lam=UF(Lam),edv=UF(edv),dV=UF(dV),dU=dU,Ls=s['Ls'],L0=L0,lam0=s['lam0'],K=s['K'])
    pickle.dump(o,open(os.path.join(outdir,name+'.pkl'),'wb')); P('intervals %d fit defect %.0e largest coefficient %.0e; jumps %.1e %.1e; Lam %.4f'%(ncov,S.fr,S.um,max(fl_(a[0]) for f in jj for a in f),max(fl_(a[1]) for f in jj for a in f),o['Lam'])); P('total errors',{str(k_):'%.0e'%v for k_,v in o['tot'].items()})
    print('RESULT node %s x=%.9f residual <= %.2e OK, memory %.0f MB'%(name,float(x),o['tot']['raw'],RSS()),flush=True)
if __name__=='__main__': node(json.load(open(sys.argv[1])),sys.argv[2])
