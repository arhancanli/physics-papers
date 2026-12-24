# Certificate for one shape file: (1) potentials, (2) residual and geometry, (3) sign count of the second variation by azimuthal number, (4) Newton-Kantorovich, (5) energy. Ball arithmetic.
import sys,time,json,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from rig import *
import scipy.linalg as sl
t00=time.time(); fl_=lambda a: float(a.mid()) if isinstance(a,arb) else float(a)
def P(*a): print(*a,'[%.0f s]'%(time.time()-t00),flush=True)
def mx(*a): return max(a,key=lambda v: float(up(v).mid()))
def mn(*a): return min(a,key=lambda v: float(v.lower().mid()))
def lo(a): return arb(a.lower())
def dsup(f,h,q,r):   # sup |f'| on |s|<=h
    S=arb(0); p=arb(1)
    for k in range(1,min(J,f.s.length())): S+=k*abs(f.s[k])*p; p*=h
    q=arb(q); T=(q**(J-1))*(J-(J-1)*q)/(1-q)**2   # sum_{k>=J} k q^(k-1)
    return up(S+abs(f.d)*T/arb(r))
def chol_ok(A):
    n=A.nrows(); L=[[arb(0)]*n for _ in range(n)]; mnp=None
    for j in range(n):
        s=A[j,j]-sum((L[j][k]*L[j][k] for k in range(j)),arb(0))
        if not s>0: return False,None
        L[j][j]=s.sqrt(); mnp=s if mnp is None else mn(mnp,s)
        for i in range(j+1,n): L[i][j]=(A[i,j]-sum((L[i][k]*L[j][k] for k in range(j)),arb(0)))/L[j][j]
    return True,mnp
def run(fn,xx=None,useS=True,L0=46,Ls=(6,6),dU=None,cs=None,q=0.3,controls=False):
    d=json.load(open(fn)); dy=lambda v: arb(int(v[0]))*arb(2)**int(v[1]); bc=[dy(v) for v in d['b']]; zc=[dy(v) for v in d['z']]; lam=dy(d['lam']); xs=xx or repr(d['x']); d['x']=xs; x=arb(xs)
    xf=fl_(x); cs=cs or ((3. if xf>.69 else 1.2,1.5),(1.5 if xf>.69 else 1.2,1.5),(min(1.5,8*(1-xf)),min(1.,6*(1-xf))))
    kap=15*x/(2*PI); kS=kap if useS else kap*0; dU=dU or max(80,2*(len(bc)//2)); S=Surf(bc,zc,d['c'],d['M']); S.nodes(d['Np']); Np=d['Np']; Np_=Np
    pv=S.pb*S.pb*arb_poly([1,0,-1])*S.pz.derivative(); I=pv.integral(); V=PI*(I(arb(1))-I(arb(-1))); dV=up(abs(V-4*PI/3)); assert all(bc[i]==0 for i in range(1,len(bc),2)) and all(zc[i]==0 for i in range(0,len(zc),2))
    # densities
    Y=[yleg(0,max(L0,Ls[0])),yleg(1,max(L0,Ls[1])),yleg(2,L0+1)]; memo={}
    def dens(names):
        def f(g):
            o=[]
            for nm in names:
                if isinstance(nm,str): o.append(TM(arb_series([1],prec=J),acb(1)) if nm=='one' else getattr(g,nm))
                else: o.append(tmpoly(Y[nm[0]][nm[1]-nm[0]],g.c0,g.r0))
            return o
        return f
    sets=[(0,0,['xn','one']+[(0,l) for l in range(0,Ls[0]+1,2)]),(0,1,['nz']+[(0,l) for l in range(1,Ls[0]+1,2)]),(1,0,['nr']+[(1,l) for l in range(1,Ls[1]+1,2)]),(1,1,[(1,l) for l in range(2,Ls[1]+1,2)]),(2,0,[(2,2),(2,4)]),(2,1,[(2,3),(2,5)])]
    fits=[];trn=[]
    for m,p,nm in sets:
        F=[]
        for n in nm:
            if n=='one': F.append([arb(1)]*Np)
            elif isinstance(n,str): F.append([getattr(g,n) for g in S.gn])
            else: F.append([Y[n[0]][n[1]-n[0]](t) for t,_ in S.tw])
        f,t=S.fit(m,p,F); fits.append(f); trn.append(t)
    P('volume defect',dV.str(3),'node fit defect %.1e largest coefficient %.1e'%(S.fr,S.um))
    cov=S.cover(q=q)
    P('intervals',len(cov),'smallest h %.2e'%min(h for _,h,_ in cov))
    r0,t0=S.certify(0,cov,q,fits[:2],[dens(s[2]) for s in sets[:2]]); r1,t1=S.certify(1,cov,q,fits[2:4],[dens(s[2]) for s in sets[2:4]]); r2_,t2=S.certify(2,cov,q,fits[4:],[dens(s[2]) for s in sets[4:]])
    jumps=r0+r1+r2_; P('largest certified jumps j0 %.2e j1 %.2e'%(max(fl_(a[0]) for s in jumps for a in s),max(fl_(a[1]) for s in jumps for a in s)))
    # geometry and convexity
    k1lo=k2lo=None; G={k:arb(0) for k in ('k','kp','W','x2','g','u1','rho','z','xq','hp','r2U','U')}; lowb={k:None for k in ('g','xn','x2','K','h')}
    for i,(c,h,g) in enumerate(cov):
        h=arb(h); rg=lambda f: f.rng(h,q); a,b_=rg(g.k1),rg(g.k2); k1lo=lo(a) if k1lo is None else mn(k1lo,lo(a)); k2lo=lo(b_) if k2lo is None else mn(k2lo,lo(b_)); G['k']=mx(G['k'],abs(a),abs(b_)); G['u1']=mx(G['u1'],t0[i][0][1].sup(h,q))
        g.gr=rg(g.g); gi=lo(g.gr); G['g']=mx(G['g'],g.gr); lowb['g']=gi if lowb['g'] is None else mn(lowb['g'],gi); G['kp']=mx(G['kp'],dsup(g.k1,h,q,g.r0)/gi,dsup(g.k2,h,q,g.r0)/gi)
        hh=g.b/g.g-1; G['hp']=mx(G['hp'],hh.sup(h,q)); xn=rg(g.xn); X2=rg(g.x2); G['x2']=mx(G['x2'],X2); G['xq']=mx(G['xq'],up(X2)/lo(xn)); G['z']=mx(G['z'],g.z.sup(h,q)); G['rho']=mx(G['rho'],up(rg(g.R2*g.b*g.b)).sqrt())
        for nm,vv in (('xn',xn),('x2',X2),('K',rg(g.k1*g.k2))): lowb[nm]=lo(vv) if lowb[nm] is None else mn(lowb[nm],lo(vv))
    Adl=arb(1)   # double layer factor from inside: 1 if F''<0 (F=rho^2 as function of z, convex body); 2 if every line meets the surface at most 4 times
    for i,(c,h,g) in enumerate(cov):
        N,N1,N2=[tmpoly(S.PF[k],g.c0,g.r0).rng(arb(h),q) for k in ('N','N1','N2')]; assert lo(g.z1.rng(arb(h),q))>0
        if N<0: continue
        Adl=arb(2); assert (N1<0) or (i<6 and N2<0 and all(tmpoly(S.PF['N2'],cov[jj][2].c0,cov[jj][2].r0).rng(arb(cov[jj][1]),q)<0 for jj in range(i))), 'line count'
    j=r0[0][1]; assert bool(1-j[1]/(4*PI)>arb('0.5')),'jump too large: Lam not bounded'; Lam=up((G['u1']+Adl*j[0])/(1-j[1]/(4*PI))); err=lambda a: up(Adl*a[0]+Lam/(4*PI)*a[1])
    ex,ez,er=err(r0[0][0]),err(r0[1][0]),err(r1[0][0]); ev=(ex+G['rho']*er+G['z']*ez)/2; edv=er+ez; P('double layer factor %d, min k1 %s k2 %s; Lam <= %s; errors v %s dv %s'%(int(fl_(Adl)),k1lo.str(5,radius=False),k2lo.str(5,radius=False),Lam.str(7,radius=False),up(ev).str(2,radius=False),up(edv).str(2,radius=False)))
    # residual, U, energy density
    val=lambda k,i: trn[k][0][i]
    def phys(b,z,R2,nr,nz,Sx,Sz,Sr): return (Sx-R2*b*Sr-z*Sz)/2, -(R2*nr*Sr+nz*Sz)
    eps0=arb(0); fU=[[],[]]; nodev=[]
    for i,g in enumerate(S.gn):
        v,dv=phys(g.b,g.z,g.R2,g.nr,g.nz,trn[0][0][i],trn[1][0][i],trn[2][0][i]); W=g.k1*g.k1+g.k2*g.k2-kap*dv; x2=g.R2*g.b*g.b+g.z*g.z
        nodev.append((g.mu*W,g.mu,g.mu*(-4*PI/60*x2*g.xn+(v*g.xn/3-x2*dv/6)/2)))
    pl=[Y[0][l] if l<len(Y[0]) else None for l in range(dU+2)]; YY=yleg(0,dU+1); YV=[[YY[l](t) for t,_ in S.tw] for l in range(dU+2)]; R2n=[1-t*t for t,_ in S.tw]
    def proj(vals,par):   # polynomial of degree <= dU+par and parity par
        s=arb_poly([0])
        for l in range(par,dU+par+1,2): s+=YY[l]*(2*sum((w*vv*YV[l][i] for i,((_,w),vv) in enumerate(zip(S.tw,vals))),arb(0))).mid()
        return arb_poly([c.mid() for c in s.coeffs()])
    pU,pm,pE=[proj([n[k] for n in nodev],0) for k in range(3)]; ph_=[proj([getattr(g,k) for g in S.gn],p_) for k,p_ in (('h',0),('h1',1),('eh',0))]
    ph=[]; 
    for k,(m,p,nm) in enumerate(sets):
        par=p; o=[]
        for jn,n in enumerate(nm):
            if not isinstance(n,str): o.append((jn,n[1],proj([trn[k][jn][i]*g.mu for i,g in enumerate(S.gn)],par)))
        ph.append(o)
    eU=em=eE=arb(0); eps_psi=[arb(0)]*6; eh3=[arb(0)]*3; hlo=None; hhi=arb(0); supU=arb(0); r2U=arb(0); supW=arb(0); mum=arb(0)
    for i,(c,h,g) in enumerate(cov):
        h=arb(h); v,dv=phys(g.b,g.z,g.R2,g.nr,g.nz,t0[i][0][0],t0[i][1][0],t1[i][0][0]); res=g.k1+g.k2+kap*v-lam; eps0=mx(eps0,res.sup(h,q)); W=g.k1*g.k1+g.k2*g.k2-kap*dv; tp=lambda p: tmpoly(p,g.c0,g.r0)
        supW=mx(supW,W.sup(h,q)); U=g.mu*W; eU=mx(eU,(U-tp(pU)).sup(h,q)); em=mx(em,(g.mu-tp(pm)).sup(h,q)); x2=g.x2; eE=mx(eE,(g.mu*(x2*g.xn*(-4*PI/60)+(v*g.xn/3-x2*dv/6)/2)-tp(pE)).sup(h,q))
        for kk_,nm_ in enumerate(('h','h1','eh')): eh3[kk_]=mx(eh3[kk_],(getattr(g,nm_)-tp(ph_[kk_])).sup(h,q))
        hr_=g.h.rng(h,q); hlo=lo(hr_) if hlo is None else mn(hlo,lo(hr_)); hhi=mx(hhi,hr_)
        ur=U.rng(h,q); supU=mx(supU,ur); r2U=mx(r2U,(g.R2*U).rng(h,q)); mum=mx(mum,g.mu.sup(h,q))
        for k in range(6):
            tr=(t0[i][k] if k<2 else t1[i][k-2] if k<4 else t2[i][k-4])
            for jn,l,p in ph[k]: eps_psi[k]=mx(eps_psi[k],(g.mu*tr[jn]-tp(p)).sup(h,q))
    allerr=(r0+r1+r2_); eps_psi=[up(eps_psi[k]+mum*mx(*[err(allerr[k][jn]) for jn,_,_ in ph[k]])) for k in range(6)]
    eps0=up(eps0+kap*ev); eU=up(eU+mum*kap*edv); supU=up(supU+mum*kap*edv); r2U=up(r2U+mum*kap*edv); supW=up(supW+kap*edv); eE=up(eE+mum*(ev*G['x2'].sqrt()/6+G['x2']*edv/12))
    P('residual sup |H+kap v-lam| <= %s; U-poly %s, mu-poly %s, energy-poly %s, psi-poly %s; conf defect %s'%tuple(a.str(3,radius=False) for a in (eps0,eU,em,eE,mx(*eps_psi),G['hp'])))
    P('sup U %s sup (1-t^2)U %s sup|W| %s'%(supU.str(5,radius=False),r2U.str(5,radius=False),supW.str(5,radius=False)))
    # ---- sign count
    lam0=lo(mn(hlo,1/hhi)); P('h=b/g in [%s, %s], errors of h, h1, eh %s'%(hlo.str(4,radius=False),hhi.str(4,radius=False),[a.str(2,radius=False) for a in eh3])); nq=dU+L0+8; nq+=nq%2; Q=[arb.legendre_p_root(nq,k,True) for k in range(nq//2)]; eh=G['hp']; out={}
    def ip(A,B,w): return arb_mat([[A[i][k]*w[k] for k in range(len(w))] for i in range(len(A))])*arb_mat([[B[j][k] for j in range(len(B))] for k in range(len(w))])
    evq=lambda p: [p(t) for t,_ in Q]; Uq=evq(pU); mq=evq(pm); r2=[1-t*t for t,_ in Q]
    trial=None
    for m in (0,1,2):
        Ym=Y[m]
        for par in (0,1):
            c=arb(cs[m][par]); ls=list(range(m+par,L0+1,2)); Yq=[evq(Ym[l-m]) for l in ls]; w=[2*wt*r2[i]**m for i,(_,wt) in enumerate(Q)]; Ut=[a+c*b for a,b in zip(Uq,mq)]; n=len(ls)
            UB=[[a*b for a,b in zip(y,Ut)] for y in Yq]; dYq=[evq(Ym[l-m].derivative()) for l in ls]; hq,h1q,eq=[evq(p) for p in ph_]; tq=[t for t,_ in Q]
            DL=[[hq[i]*(l*(l+1))*y[i]-h1q[i]*(r2[i]*dy_[i]-m*tq[i]*y[i])+m*m*eq[i]*y[i] for i in range(len(Q))] for l,y,dy_ in zip(ls,Yq,dYq)]   # the Dirichlet operator on the block functions
            Fq=[[a-b_ for a,b_ in zip(u,v_)] for u,v_ in zip(DL,UB)]; A=ip(Fq,Yq,w); A=(A+A.transpose())*(arb(1)/2); lm=ls[-1]; eD=2*n*(eh3[0]*lm*(lm+1)+eh3[1]*2*lm*(lm+1)+eh3[2]*m*m); e1=eU+c*em+eD
            if True:
                k=2*m+par; psi=[evq(p) for _,_,p in ph[k]]; sig=[evq(Ym[l-m]) for _,l,_ in ph[k]]; M=ip(sig,psi,w); ns=len(psi); M=arb_mat([[(M[i,j]+M[j,i])/2 for j in range(ns)] for i in range(ns)]); Gm=ip(psi,Yq,w); Mi=M.inv(); C=Mi*Gm; A=A+(Gm.transpose()*C)*kS; assert chol_ok(M)[0]
                PP=ip(psi,psi,w); N2=Mi*PP*Mi.transpose(); z1=sum((up(N2[i,i]).sqrt() for i in range(ns)),arb(0)); e1+=kap*arb(2).sqrt()*eps_psi[k]*(2*z1+z1*z1)
                Fq=[[f+kS*sum((C[s,i]*psi[s][kq] for s in range(ns)),arb(0)) for kq,f in enumerate(Fq[i])] for i in range(n)]
            FY=ip(Fq,Yq,w); GT=ip(Fq,Fq,w)-FY*FY.transpose(); L1=ls[-1]+2; beta=lo(lam0*L1*(L1+1)-supU-c*mum-e1)
            Aup=A-GT*(1/beta)-arb_mat([[e1 if i==j else arb(0) for j in range(n)] for i in range(n)]); Aup=arb_mat([[(Aup[i,j]+Aup[j,i])/2 for j in range(n)] for i in range(n)])
            a=np.array([[fl_(Aup[i,j]) for j in range(n)] for i in range(n)]); evl,evc=np.linalg.eigh(a); nneg=int((evl<=0).sum())
            Ad=Aup
            if nneg: X=arb_mat([[arb(float(evc[i,j])) for j in range(nneg)] for i in range(n)]); Ad=Aup+X*X.transpose()*arb(200)
            ok,mp=chol_ok(Ad); ok0=chol_ok(Aup)[0]; P('m=%d parity %d: form >= %s mass off a space of dimension %d: %s (without deflation: %s); eigenvalues %s, e1 %s, coupling %.1e'%(m,par,c.str(3,radius=False),nneg,ok,ok0,np.round(evl[:4],4),up(e1).str(2,radius=False),max(fl_(GT[i,i]) for i in range(n))/fl_(beta)))
            out[m,par]=(ok,nneg)
            if m==0 and par==0:   # trial function in the span of the densities, mean zero
                ns=len(psi); sl_=[l for _,l,_ in ph[0]]; dsg=[evq(Ym[l].derivative()) for l in sl_]; H=ip([[hq[i]*r2[i]*v_[i] for i in range(len(Q))] for v_ in dsg],dsg,[2*wt for _,wt in Q])-ip(sig,[[a*b for a,b in zip(s,Uq)] for s in sig],w)+M*kap; MM=ip(sig,[[a*b for a,b in zip(s,mq)] for s in sig],w); me=ip(sig,[mq],w)
                hf=lambda X,nr,nc: np.array([[fl_(X[i,j]) for j in range(nc)] for i in range(nr)]); Hf,Mf,mf=hf(H,ns,ns),hf(MM,ns,ns),hf(me,ns,1)[:,0]; Z=sl.null_space(mf[None,:]); e,vv=sl.eigh(Z.T@Hf@Z,Z.T@Mf@Z); ze=Z@vv[:,0]
                ze=[arb(float(a)) for a in ze]; mean0=sum((ze[i]*me[i,0] for i in range(ns)),arb(0)); area0=me[0,0]*arb(2).sqrt(); ze[0]-=(mean0/me[0,0]).mid()
                zv=arb_mat([[a] for a in ze]); qq=(zv.transpose()*H*zv)[0,0]; mass=(zv.transpose()*MM*zv)[0,0]; n1=sum((abs(a) for a in ze),arb(0)); n2=sum((a*a for a in ze),arb(0)); rest=abs(sum((ze[i]*me[i,0] for i in range(ns)),arb(0)))+em*arb(2).sqrt()*n2.sqrt()
                qerr=eU*n2+eh3[0]*(sl_[-1]*(sl_[-1]+1))*n2+kap*n1*n1*arb(2).sqrt()*eps_psi[0]; # remaining mean: function zeta-rest/area; change of Q bounded by 2 w1 |zeta||rest|/.. below
                trial=(up(qq+qerr),lo(mass-em*n2),up(mass+em*n2),up(rest))
    # m>=3: lam0 (1-s) m(m+1)+s m^2/(h(1-t^2))-U >= c3 mu, multiplied by h(1-t^2), for one s (then it holds for all larger m)
    c3=arb('0.2'); best=None
    for s10 in (10,8,6,4,2,0):
        s_=arb(s10)/10; w3=None
        for ic,(cc,h,g) in enumerate(cov):
            v,dv=phys(g.b,g.z,g.R2,g.nr,g.nz,t0[ic][0][0],t0[ic][1][0],t1[ic][0][0]); U=g.b*g.b*(g.k1*g.k1+g.k2*g.k2-kap*dv+c3); r_=up((g.R2*(U-g.h*(lam0*(1-s_)*12))-s_*9).rng(arb(h),q)); w3=r_ if w3 is None else mx(w3,r_)
        w3=w3+G['rho']**2*kap*edv
        if best is None or fl_(w3)<fl_(best[1]): best=(s10/10,w3)
    ok3=bool(best[1]<0); P('m>=3: pointwise test with share %s: max %.4f < 0: %s'%(best[0],fl_(best[1]),ok3))
    area=2*PI*2*(YY[0](arb(0))*sum((2*w*pm(t)*YY[0](t) for t,w in S.tw),arb(0))); area=area+arb(0,up(4*PI*em)); Dh=2*PI*sum((2*w*pE(t) for t,w in S.tw),arb(0))+arb(0,up(4*PI*eE))
    w1=up(supW+kap*Lam); m_rest=trial[3]*2*PI/lo(area)  # constant to subtract
    q1=up(trial[0]+(2*w1*trial[1].sqrt()*m_rest+w1*m_rest**2)*10); mu1=lo(-q1/trial[2]); P('trial function: Q/mass <= %s'%up(-mu1).str(6,radius=False))
    # ---- Newton-Kantorovich
    c2=arb(cs[0][0]); k=G['k']; kp=G['kp']; Hmax=2*k; C0=1/lo(mn(mu1,c2)-2*k*eps0); assert bool(C0>0),'trial function or gap not positive'; om=arb(30); ar=lo(area).sqrt(); Lh=up(G['g']*PI/2); Km=mx(arb(0),-lowb['K'])
    a1=mx(C0,(C0*w1+1)/ar/om); a7=(w1*a1+1)/ar; a3=1+w1*a1+a7*0+(1+w1*a1)*0; a3=1+w1*a1; a2=(a1*a3).sqrt(); a4=(a3**2+Km*a2**2).sqrt(); a6=(a4*(a4**2+k**2*a2**2).sqrt()/PI).sqrt(); a5=a1/ar+a6*Lh
    # with a c-part in (f,c): eta=eta0+c/|G|, -Lap eta0 = P(f+W eta-kap S eta): covered by a1 (total) and a3
    x_lo=lowb['x2'].sqrt(); ca=PI/2*G['xq']/x_lo; gv=4*PI*arb('1.01'); r0n=up(eps0*up(area).sqrt()*1+om*dV)
    def theta(r):
        e5,e6=a5*r,a6*r; e=mx(e5,e6); assert k*e<0.01 and e<0.01; Lip=ca*(e6+k*e5); assert Lip<0.05; il=Lip/(1-Lip); lamv=abs(lam)+a7*r
        per=4*k**2*e6**2*a1+(2.1*k*a3*r+(2.5*kp+8*k**2*e6)*a2*r+8*k*e6**2*a4*r)*a5+(2.2*k*e5+1.7*e6**2)*a3+(3.3*kp*a1*r+4*k*a2*r+3.3*e6*a4*r)*a6
        dv=(gv+1.1*Lam)*e5; vm=2*PI*arb('1.01')  # sup v <= v_ball(0)=2 pi
        cou=kap*a1*(2*k**2*e5*vm+2*k*(1+k*e5)*dv+2.1*k*e5*gv+Lam*(3.2*(k*e5+e6)+1.1*il)+Lam*(4.5*k*e5+1.2*il))
        mul=(lamv*2*k**2*e5+a7*r*2*k)*a1+a7*2.1*k*e5*up(area).sqrt()+om*2.1*k*e5*a1*up(area).sqrt()
        return up(per+cou+mul)
    r=up(r0n*2); th=theta(r); good=bool(r0n+th*r<r and th<1); P('NK: C0 %s w1 %s alphas %s; |F(0)| %s; r %s theta(r) %s -> %s'%(C0.str(4,radius=False),w1.str(4,radius=False),[round(fl_(a),2) for a in (a1,a2,a3,a4,a5,a6,a7)],r0n.str(3,radius=False),r.str(3,radius=False),th.str(3,radius=False),good))
    R=mpf_big(theta,r0n); P('uniqueness/solution radius: contraction also for r up to %.2e (theta %.3f)'%(R,fl_(theta(arb(R)))))
    # ---- transfer of the index
    dl=k*a5*r+a6*r; Lip=ca*dl; il=Lip/(1-Lip); dH=a7*r+kap*(gv+1.1*Lam)*a5*r+eps0; assert bool(lowb['xn']>0),'not star-shaped'; mr=up((G['rho']/lo(S.pb(arb(0))))**2); d2=arb('1.1')*(mr-arb('0.5'))*dH+5*mr*kp*Lh*dl; d1=dH+d2; dW=2.1*k*(d1+d2)+(d1+d2)**2+kap*(2*dl*gv+Lam*(3.2*dl+1.1*il)); loss=up(dW+6*dl*w1*2+kap*Lam*(3*il+10*dl)+3*dl*3)
    cmin=arb(min(min(v) for v in cs)); tr_ok=bool(loss<cmin/2) and bool(loss<arb('0.1')); P('index transfer: loss in the form <= %s x mass (gaps %s, trial %s; (rho_max/rho_equator)^2 <= %s, min x.nu >= %s): %s'%(loss.str(3,radius=False),cs,mu1.str(4,radius=False),mr.str(5,radius=False),lowb['xn'].str(4,radius=False),tr_ok))
    # ---- energy
    Eh=area+kap*Dh; B=(Eh-4*PI*(1+2*x))/(4*PI); dE=up((r0n+(a3+a1*w1+a7*ar*2+1)*2*r)*(a1*r)*2+abs(lam)*dV); B=B+arb(0,up(dE/(4*PI))); D_=Dh; P('surface energy/4pi',(area/(4*PI)).str(12),'D_h',D_.str(12),'ENERGY OF THE SADDLE ABOVE THE BALL B(%s) ='%d['x'],B.str(12))
    good_all=good and tr_ok and ok3 and all(v[0] for v in out.values()) and [out[0,0][1],out[0,1][1],out[1,0][1],out[1,1][1],out[2,0][1],out[2,1][1]]==[1,1,1,1,0,0] and bool(mu1>3*loss)
    print('RESULT x=%s'%d['x'],'OK' if good_all else 'FAIL','negative directions 1, kernel = isometries (5), B in',B.str(10)); return good_all
def mpf_big(theta,r0n):
    R=1e-3
    while R>1e-14:
        try:
            if bool(theta(arb(R))<0.9 and r0n<0.1*R): return R
        except AssertionError: pass
        R/=1.5
    return 0.
if __name__=='__main__': run(sys.argv[1],*( [sys.argv[2]] if len(sys.argv)>2 and sys.argv[2]!='-' else [None]),useS=not (len(sys.argv)>3 and sys.argv[3]=='noS'))
