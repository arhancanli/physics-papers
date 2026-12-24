# Program 1 for whole intervals of x, stage 2: ALL real x with |x-x0|<=D. S_x = polynomial of degree N in u=(x-x0)/D through the N+1 node surfaces (Chebyshev-Lobatto points).
# Every checked function F(t;x) (residual with the TRUE potential, U, mu, mu S[s_k], ...) extends analytically to |x-x0|<=R: the kernel 1/|X_x(p)-X_x(p')| does, as long as the
# displacement field X_x-X_x0 has Lipschitz constant l<sqrt2-1 against the chord of S_x0, with |S_x[f]| <= sup|f mu_x/mu_0| (1-2l-l^2)^(-1/2) sup S_x0[1].
# So F = interpolation of the node polynomials + error, error <= Leb max(node errors) + TT sup_{|x-x0|=R}|F|. No harmonic function is continued to complex x.
# usage: xjoin.py CELL.json NODEFOLDER [option=value ...]   options: q=5.0 Ns=64 noS=1 half=1 shiftx=1e-4 (controls)
import sys,os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from xnode import *
def chol_ok(A):   # Cholesky in ball arithmetic: True proves A>0
    n=A.nrows(); L=[[arb(0)]*n for _ in range(n)]
    for j in range(n):
        s=A[j,j]-sum((L[j][k]*L[j][k] for k in range(j)),arb(0))
        if not s>0: return False,None
        L[j][j]=s.sqrt()
        for i in range(j+1,n): L[i][j]=(A[i,j]-sum((L[i][k]*L[j][k] for k in range(j)),arb(0)))/L[j][j]
    return True,None
def largest(theta,r0n):   # largest tested r with theta(r)<0.9 and |F(0)|<0.1 r
    R=1e-3
    while R>1e-14:
        try:
            if bool(theta(arb(R))<0.9 and r0n<0.1*R): return R
        except AssertionError: pass
        R/=1.5
    return 0.
def lowest(H,M,q):   # floating point: lowest vector of H z = e M z with q.z=0 (only a trial vector)
    Z=np.linalg.svd(q.reshape(1,-1))[2][1:].T; L=np.linalg.inv(np.linalg.cholesky(Z.T@M@Z)); w,v=np.linalg.eigh(L@(Z.T@H@Z)@L.T); return Z@(L.T@v[:,0])
def linecount(pb,pz,n,Nt=400,Ns=32):   # for all real x of the cell: z'>0 on [0,1]; F(z)=rho^2, F''=N/z'^3 strictly decreasing for z>0 wherever F''>=0  => every line meets S_x at most 4 times
    der=lambda p,k: p if k==0 else der([a.derivative() for a in p],k-1)
    bs=[der(pb,k) for k in range(5)]; zs=[der(pz,k) for k in range(1,5)]; hw=arb(1)/Ns; memo={}
    def bd(tag,ps,a,j,c,r):
        if (tag,a,j) not in memo: memo[tag,a,j]=up(abs(tmpoly(ps[j],c,r).d))
        return memo[tag,a,j]
    for e in range(Ns):
        uc=(arb(2*e+1)/Ns-1).mid(); dv=[up((abs(uc)+hw)**j-abs(uc)**j) if j else arb(0) for j in range(n)]; cen=lambda ps: sum((p*(uc**j) for j,p in enumerate(ps)),arb_poly([0])); cb=[cen(p) for p in bs]; cz=[cen(p) for p in zs]; init=True
        for a in range(Nt):
            c=(arb(2*a+1)/(2*Nt)).mid(); r=arb('0.500001')/Nt
            def val(cp,ps,tag):
                T_=tmpoly(cp,c,r); v=sum((dv[j]*bd(tag,ps,a,j,c,r) for j in range(1,n)),arb(0)); return T_.d.real+arb(0,up(v))
            b=[val(cb[k],bs[k],k) for k in range(5)]; z=[None]+[val(cz[k],zs[k],10+k) for k in range(4)]; t=c+arb(0,r); B2=[sum((math.comb(k,i)*b[i]*b[k-i] for i in range(k+1)),arb(0)) for k in range(5)]
            F=[None]+[(1-t*t)*B2[k]-2*k*t*B2[k-1]-(k*(k-1)*B2[k-2] if k>1 else 0) for k in range(1,5)]
            N0=F[2]*z[1]-F[1]*z[2]; dN=F[3]*z[1]-F[1]*z[3]; ddN=F[4]*z[1]+F[3]*z[2]-F[2]*z[3]-F[1]*z[4]; N1=dN*z[1]-3*N0*z[2]; dN1=ddN*z[1]+dN*z[2]-3*dN*z[2]-3*N0*z[3]; N2=dN1*z[1]-4*N1*z[2]
            assert z[1]>0,'z prime'
            if N0<0 or N1<0: init=False if not (N2<0) else init; continue
            assert init and N2<0,'line count at t=%s x-part %d: %s %s %s'%(c.str(4,radius=False),e,N0.str(5),N1.str(5),N2.str(5))
def lipschitz(Bt,Zt,n,K,Gd=360,near=14):   # l_j: Lipschitz constant of the field X_j = coefficient of u^j against the chord of X_0 (surfaces of revolution: max of the ratio on the meridian half plane and sup|b_j/b_0|)
    h=math.pi/(2*Gd); th=[(a+.5)*math.pi/Gd for a in range(Gd)]; pb=[leg2mono([Bt[j,l] for l in range(K+1)]) for j in range(n)]; pz=[leg2mono([Zt[j,l] for l in range(K+1)]) for j in range(n)]; T=arb_poly([0,1]); R2=arb_poly([1,0,-1])
    A=[T*p-R2*p.derivative() for p in pb]; z1=[p.derivative() for p in pz]; Ap=[p.derivative() for p in A]; z2=[p.derivative() for p in z1]; M=np.zeros((n,2,Gd)); sp=np.zeros((n,Gd)); lowg=np.zeros(Gd); L2=0.; rb=np.zeros(n); HU=1e-12
    for a in range(Gd):
        t=arb(math.cos(th[a])); s=arb(math.sin(th[a])); ta,tb=math.cos(th[a]+h*1.000001),math.cos(max(0,th[a]-h*1.000001)); c=arb((ta+tb)/2); r=arb((tb-ta)/2*1.0000001); rng=lambda p: tmpoly(p,c,r).d.real; Rm=arb(max(0.,1-max(abs(ta),abs(tb))**2 if ta*tb>0 else 1-max(abs(ta),abs(tb))**2)); RM=arb(1. if ta*tb<=0 else 1-min(abs(ta),abs(tb))**2)
        for j in range(n):
            M[j,0,a]=float((pb[j](t)*s).mid()); M[j,1,a]=float(pz[j](t).mid()); sp[j,a]=float(up((up(abs(rng(A[j])))**2+RM*up(abs(rng(z1[j])))**2).sqrt()).mid())*(1+HU); rb[j]=max(rb[j],float((up(abs(rng(pb[j])))/lo(rng(pb[0]))).mid())*(1+HU))
        A0=rng(A[0]); Z0=rng(z1[0]); a_=lo(abs(A0)) if not A0.contains(0) else arb(0); z_=lo(abs(Z0)) if not Z0.contains(0) else arb(0); lowg[a]=float(lo((a_*a_+Rm*z_*z_).sqrt()).mid())*(1-HU)   # lower bound of the speed |m_0'(theta)|
        # m_0'' = (-sin A', -(cos z1 - sin^2 z2))
        L2=max(L2,float(up((RM*up(abs(rng(Ap[0])))**2+up(abs(rng(T*z1[0]-R2*z2[0])))**2).sqrt()).mid())*(1+HU))
    out=[]; I=np.arange(Gd); far=abs(I[:,None]-I[None,:])>=near; dl=(near+1)*2*h; ch=np.sqrt(((M[0][:,:,None]-M[0][:,None,:])**2).sum(0)); den=ch-h*(sp[0][:,None]+sp[0][None,:]); assert den[far].min()>0
    # near pairs: chord/|dtheta| = |mean of m_0'| >= speed at a point of the interval - L2 dl/2 ; field: mean speed
    win=lambda v: np.array([v[max(0,a-near-1):a+near+2].max() for a in range(Gd)])
    ln=lowg-L2*dl/2; assert ln.min()>0,'near pairs'
    smax=np.array([sp[j].max() for j in range(n)])
    for j in range(n):
        num=np.sqrt(((M[j][:,:,None]-M[j][:,None,:])**2).sum(0))+h*(sp[j][:,None]+sp[j][None,:]); out.append(max((num[far]/den[far]).max(),(win(sp[j])/ln).max(),rb[j])*(1+1e-9))
    return out
def join(cf,folder,**op):
    P=lambda *a: (print(*a,'[%.0f s, %.0f MB]'%(time.time()-T00[0],RSS()),flush=True),guard('join'))
    T00[0]=time.time(); ctx.prec=300; c_=json.load(open(cf)); N=c_['N']; x0,D=UN(c_['x0']),UN(c_['D']); names=c_['nodes']
    if op.get('half'): names=names[::2]; N//=2
    n=N+1; O=[pickle.load(open(os.path.join(folder,nm+'.pkl'),'rb')) for nm in names]; xs=[UN(o['x']) for o in O]; us=[(x-x0)/D for x in xs]
    if op.get('shiftx'): us=[u+arb(op['shiftx'])/D for u in us]   # control: node surfaces used at the wrong x
    for j,u in enumerate(us): assert bool(abs(u-(PI*j/N).cos())<arb(10)**-60)
    assert xs[0]==x0+D and xs[N]==x0-D and xs[N//2]==x0
    V=arb_mat([[u**j for j in range(n)] for u in us]).inv(); K=max(o['K'] for o in O); Ls,L0,lam00=O[0]['Ls'],O[0]['L0'],O[0]['lam0']; assert all((o['Ls'],o['L0'],o['lam0'])==(Ls,L0,lam00) for o in O); dU=max(o['dU'] for o in O); sets=SETS(Ls)+[(3,0,[]),(3,1,[])]; Y=[yleg(m,L0+1) for m in (0,1,2,3)]
    Leb=arb(0)
    for k in range(400):
        u=(arb(2*k+1)/400-1)+arb(0,arb(1)/400); L_=arb(0)
        for i in range(n):
            w=arb(1)
            for j in range(n):
                if j!=i: w*=(u-us[j])/(us[i]-us[j])
            L_+=abs(w)
        Leb=mx(Leb,L_)
    gap=arb(max(float(us[i]-us[i+1]) for i in range(N))/2*1.0000001)
    tay=lambda f: V*arb_mat([f(o) for o in O]); pad=lambda c: [UN(a) for a in c]+[arb(0)]*(K+1-len(c)); Bt=tay(lambda o:pad(o['bc'])); Zt=tay(lambda o:pad(o['zc'])); lt=tay(lambda o:[UN(o['lam'])])
    pb=[leg2mono([Bt[j,l] for l in range(K+1)]) for j in range(n)]; pz=[leg2mono([Zt[j,l] for l in range(K+1)]) for j in range(n)]
    P('cell [%.8f, %.8f], %d nodes, K %d: Lebesgue constant %.2f'%(fl_(x0-D),fl_(x0+D),n,K,fl_(Leb)))
    if not op.get("skipline"): linecount(pb,pz,n)
    P('every line meets S_x at most 4 times, for all x of the cell'); Lj=lipschitz(Bt,Zt,n,K); P('Lipschitz constants of the Taylor fields',' '.join('%.1e'%a for a in Lj)); kapR=None
    # ---- bounds on the circle |u|=q
    d1=lambda p:[a.derivative() for a in p]; pb1=d1(pb);pb2=d1(pb1);pb3=d1(pb2);pz1=d1(pz);pz2=d1(pz1);pz3=d1(pz2); fam=dict(b=pb,b1=pb1,b2=pb2,b3=pb3,z=pz,z1=pz1,z2=pz2,z3=pz3); dsc=lambda e: acb(arb(0,up(e)),arb(0,up(e))); upc=lambda v: arb(abs(v).upper())
    Nt=int(op.get('Nt',320 if x0-D<arb('0.71') else 80)); base0=[]
    for a in range(Nt): c=(arb(2*a+1)/(2*Nt)).mid(); r=arb('0.500001')/Nt; base0.append((c,r,{k:[(p(c),up(abs(tmpoly(p,c,r).d-acb(p(c))))) for p in ps] for k,ps in fam.items()}))
    def sqb(z):
        m=acb(z.real.mid(),z.imag.mid()); e=upc(z-m)
        if not lo(m.real)-e>0: raise ZeroDivisionError
        w=m.sqrt(); return w+dsc(e/lo(w.real))
    def inv(z):
        if z.contains(0): raise ZeroDivisionError
        return 1/z
    def geom(B,t):
        b,b1,b2,b3,z,z1,z2,z3=[B[k] for k in ('b','b1','b2','b3','z','z1','z2','z3')]; R2=1-t*t; A=t*b-R2*b1; Ap=b+3*t*b1-R2*b2; App=4*b1+5*t*b2-R2*b3; g2=A*A+R2*z1*z1; g=sqb(g2); ig=inv(g); ib=inv(b); o={}; i3=ig*ig*ig; g2p=2*A*Ap-2*t*z1*z1+2*R2*z1*z2
        nk=z1*(R2*Ap+t*A)-A*R2*z2; nkp=z2*(R2*Ap+t*A)+z1*(R2*App+A-t*Ap)-Ap*R2*z2+2*t*A*z2-A*R2*z3
        o['g']=g; o['b']=b; o['nr']=z1*ig; o['nz']=A*ig; o['k2']=z1*ig*ib; o['k1']=nk*i3; o['H']=o['k1']+o['k2']; o['K']=o['k1']*o['k2']; o['xn']=(R2*b*z1+z*A)*ig; o['mu']=b*g; o['h']=b*ig; o['h1']=(b1*g2-b*g2p/2)*i3; o['eh']=(z1*z1-b*b-2*t*b*b1+R2*b1*b1)*ig*ib; o['x2']=R2*b*b+z*z; o['rho2']=R2*b*b; o['z']=z
        o['kp1']=(nkp*g2-nk*g2p*3/2)*i3*ig*ig*ig; o['kp2']=(z2*g2*b-z1*(g2p*b/2+g2*b1))*i3*ib*ib*ig; return o
    def circle(q):
        l=sum((arb(Lj[j])*q**j for j in range(1,n)),arb(0)); de=1-2*l-l*l
        if not de>0 or not l<1: raise ZeroDivisionError
        Nc=24; ru=q*PI/(2*Nc)*arb('1.0001'); qm=q+ru; cen=[acb(q*(PI*(2*k+1)/(2*Nc)).cos(),q*(PI*(2*k+1)/(2*Nc)).sin()) for k in range(Nc)]; cen=[acb(v.real.mid(),v.imag.mid()) for v in cen]; Bq={}; OS={}; RT={}
        def mb(d,k,v): v=up(v); d[k]=v if k not in d else mx(d[k],v)
        for (c,r,pre) in base0:
            t=c+arb(0,r); g0=geom({k:acb(v[0][0])+acb(arb(0,v[0][1])) for k,v in pre.items()},t); R1=up(1-t*t).sqrt(); m0=lo(abs(g0['mu'])); yl={nm:up(abs(tmpoly(Y[nm[0]][nm[1]-nm[0]],c,r).d.real))*R1**nm[0] for s_ in sets for nm in s_[2] if not isinstance(nm,str)}
            for uk in cen:
                B={}
                for k,v in pre.items():
                    m=acb(0); e=arb(0); pw=acb(1)
                    for j,(p0,vr) in enumerate(v): m+=pw*p0; e+=qm**j*vr+(j*qm**(j-1)*ru*abs(p0) if j else 0); pw*=uk
                    B[k]=m+dsc(e)
                if not lo(B['b'].real)>0: raise ZeroDivisionError
                o=geom(B,t); rt=up(abs(o['mu'])/m0)
                for k in ('H','k1','k2','mu','h','h1','eh','x2','xn','z','nz'): mb(Bq,k,abs(o[k]))
                mb(Bq,'nr',R1*abs(o['nr'])); mb(Bq,'rho',R1*abs(o['b'])); mb(RT,'one',rt); mb(RT,'xn',rt*abs(o['xn'])); mb(RT,'nz',rt*abs(o['nz'])); mb(RT,'nr',rt*R1*abs(o['nr']))
                for nm,v in yl.items(): mb(RT,nm,rt*v)
                for k in ('g','k1','k2','K','mu','h','x2','xn','rho2','z','b','kp1','kp2'): mb(OS,k,abs(o[k]-g0[k]))
        La0=arb(O[N//2]['Lam']); Th=up(La0/de.sqrt()); kR=15*(x0+q*D)/(2*PI); lamR=sum((abs(lt[j,0])*q**j for j in range(n)),arb(0)); S={k:up(Th*v) for k,v in RT.items()}; MF={}
        v=(S['xn']+Bq['rho']*S['nr']+Bq['z']*S['nz'])/2; dv=Bq['nr']*S['nr']+Bq['nz']*S['nz']; W=Bq['k1']**2+Bq['k2']**2+kR*dv
        MF.update(raw=up(Bq['H']+kR*v+lamR),U=up(Bq['mu']*W),en=up(Bq['mu']*(4*PI/60*Bq['x2']*Bq['xn']+(v*Bq['xn']/3+Bq['x2']*dv/6)/2)),S1=S['one'],mu=Bq['mu'],h=Bq['h'],h1=Bq['h1'],eh=Bq['eh'])
        for f in range(6):
            for j,nm in enumerate(sets[f][2]):
                if not isinstance(nm,str): MF[f,j]=up(Bq['mu']*S[nm])
        rho=q+(q*q-1).sqrt(); TT=up(arb('1.0001')*q/(q-1)*2/((q*q-1).sqrt()*(rho**N-rho**(-N)))); return dict(q=q,l=l,TT=TT,MF=MF,OS=OS,Bq=Bq,Th=Th)
    best=None
    for qv in ([float(op['q'])] if 'q' in op else (3.,3.5,4.,4.5,5.,5.5,6.,7.,8.)):
        try: w=circle(arb(repr(qv)))
        except ZeroDivisionError: continue
        if best is None or fl_(w['TT']*w['MF']['raw'])<fl_(best['TT']*best['MF']['raw']): best=w
    assert best is not None,'no admissible disc'; q,TT,MF=best['q'],best['TT'],best['MF']; q2=arb('2.5'); OS=circle(q2)['OS']   # oscillations of the geometric functions for the ranges between nodes: smaller disc
    P('disc |x-x0|<=%.4f (q=%.1f): l=%.3f, sup S[1] on it <= %.1f, sup|residual| <= %.0f, remainder factor %.1e'%(fl_(q*D),fl_(q),fl_(best['l']),fl_(best['Th']),fl_(MF['raw']),fl_(TT)))
    cau=gap/(q2-1); small=lambda key: up(Leb*arb(max(o['tot'][key] for o in O))+TT*MF[key])
    E_={k:small(k) for k in ('U','mu','en','h','h1','eh','S1','raw')}; epsi=[mx(*[small((f,j)) for j,nm in enumerate(sets[f][2]) if not isinstance(nm,str)]) for f in range(6)]; eps0=E_['raw']
    if op.get('noremainder'): eps0=up(Leb*arb(max(o['tot']['raw'] for o in O))); P('DEBUG: remainder of the residual switched off, NOT A PROOF')
    pt={k:tay(lambda o:[UN(o['pol'][k][l]) if l in o['pol'][k] else arb(0) for l in range(dU+2)]) for k in ('U','mu','en','h','h1','eh','S1')}; pk=list(O[0]['psi']); ps={k:tay(lambda o:[UN(o['psi'][k][l]) if l in o['psi'][k] else arb(0) for l in range(dU+2)]) for k in pk}; sl2=[(arb(2*l+1)/2).sqrt() for l in range(dU+2)]
    near_=lambda k: up(gap*sum((sl2[l]*sum((j*abs(pt[k][j,l]) for j in range(1,n)),arb(0)) for l in range(dU+2)),arb(0))+2*E_[k])   # |F(t;x)-F(t;nearest node)|
    nb=lambda k,e: (lo(arb(min(o['G'][k][0] for o in O))-e),up(arb(max(o['G'][k][1] for o in O))+e))
    vU,vmu,vh=near_('U'),up(cau*OS['mu']),up(cau*OS['h']); G={k:nb(k,cau*OS[k]) for k in ('g','k1','k2','K','mu','h','x2','xn','rho2','z')}; kM=15*(x0+D)/(2*PI); edvm=arb(max(o['edv'] for o in O)); Wm=arb(max(abs(o['G']['W'][e]) for o in O for e in (0,1))); muM,mulo=G['mu'][1],G['mu'][0]
    G['U']=nb('U',vU+muM*kM*edvm); G['W']=nb('W',(vU+Wm*vmu)/mulo+kM*edvm); Um=mx(abs(G['U'][0]),abs(G['U'][1])); hM,hm=G['h'][1],G['h'][0]; lam0=lo(mn(hm,1/hM))
    rh=G['rho2'][1].sqrt(); SH=('1','0.8','0.6','0.4','0.2'); m3=[None]*len(SH); TC=[((arb(2*a+1)/160).mid(),arb('0.5000001')/80) for a in range(80)]   # m>=4 is tested on t-intervals at every sub-interval of u, see below; m=3 by a matrix block without S
    Lam=up(arb(max(o['Lam'] for o in O))+near_('S1')); supW=mx(abs(G['W'][0]),abs(G['W'][1])); kp=up(arb(max(o['G']['kp'][1] for o in O))+cau*mx(OS['kp1'],OS['kp2']))
    P('for all x in the cell: residual <= %.2e, U %.1e, mu S[s] %.1e, h %.1e; Lam <= %.4f; |W| <= %.2f; h in [%.3f,%.3f]; curvature derivative <= %.2f'%(fl_(eps0),fl_(E_['U']),max(fl_(a) for a in epsi),fl_(E_['h']),fl_(Lam),fl_(supW),fl_(hm),fl_(hM),fl_(kp)))
    # ---- volume: V(u) is a polynomial in u; sup over [-1,1] of |V-4pi/3| by Taylor shifts
    qn=(3*K+4)//2; qn+=qn%2; vp=arb_poly([0])
    for a in range(qn//2):
        t,w=arb.legendre_p_root(qn,a,True); bu=arb_poly([p(t) for p in pb]); zu=arb_poly([p(t) for p in pz1]); vp+=bu*bu*zu*(2*w*(1-t*t)*PI)
    vp-=4*PI/3; dV=arb(0)
    for a in range(100): cc=vp(arb_poly([(arb(2*a+1)/100-1).mid(),1])).coeffs(); dV=mx(dV,sum((abs(v)*(arb(1)/100)**i for i,v in enumerate(cc)),arb(0)))
    # ---- sign count at sub-intervals of u
    ctx.prec=200; nq=2*((dU+L0+10)//2); QN=[arb.legendre_p_root(nq,a,True) for a in range(nq//2)]; tq=[t for t,_ in QN]; r2=[1-t*t for t in tq]; YY=yleg(0,dU+1); VM=arb_mat([[YY[l](t) for t in tq] for l in range(dU+2)]); YP=yleg(0,dU+1); NQ=len(tq)
    Yv=[[[p(t) for t in tq] for p in Y[m]] for m in (0,1,2,3)]; Yd=[[[d_(t) for t in tq] for d_ in [p.derivative() for p in Y[m]]] for m in (0,1,2,3)]; ip=lambda A,B,w: arb_mat([[a*b for a,b in zip(r_,w)] for r_ in A])*arb_mat(B).transpose()
    xf=fl_(x0+D); Ns=int(op.get('Ns',192 if xf<.76 else 64 if xf<.86 else 128)); hw=arb(1)/Ns; cs=[[2.5,1.4],[1.1,1.4],[min(1.4,7.5*(1-xf)),min(1.,5.5*(1-xf))],[min(.2,3*(1-xf))]*2]; UR=Um; mu1=None; allok=True; worst=None; tab=[]; ALO=AHI=None; XJ=[]; noS=0 if op.get('noS') else 1
    for e in range(Ns):
        uc=(arb(2*e+1)/Ns-1).mid(); pw=arb_mat([[uc**j for j in range(n)]]); dvj=[up((abs(uc)+hw)**j-abs(uc)**j) if j else arb(0) for j in range(n)]
        cen=lambda M_: pw*M_; var=lambda M_: up(sum((sl2[l]*sum((abs(M_[j,l])*dvj[j] for j in range(1,n)),arb(0)) for l in range(dU+2)),arb(0))); val={k:[(cen(pt[k])*VM)[0,a] for a in range(NQ)] for k in pt}; wU,wm,wh=var(pt['U']),var(pt['mu']),var(pt['h']); eh=up((wh+2*E_['h'])/lam0); assert eh<arb('0.5'); xc=x0+D*uc
        # m>=4: s 16/(h(1-t^2))+(1-s) 20 lam0 - U >= 0.2 mu, multiplied by h(1-t^2), for one share s (the same on the whole cell); larger m are larger
        pc=[sum((YP[l]*sum((pt[k_][j,l]*pw[0,j] for j in range(n)),arb(0)).mid() for l in range(0,dU+1,2)),arb_poly([0])) for k_ in ('U','h','mu')]
        for ct_,rt_ in TC:
            Uv,hv,mv=[tmpoly(p_,ct_,rt_).d.real+arb(0,up(w_+E_[k_])) for p_,w_,k_ in zip(pc,(wU,wh,wm),('U','h','mu'))]; tv=ct_+arb(0,rt_); Rv=1-tv*tv
            for a_,s_ in enumerate(SH): q_=up(Rv*hv*(Uv+arb('0.2')*mv-20*(1-arb(s_))*lam0)-16*arb(s_)); m3[a_]=q_ if m3[a_] is None else mx(m3[a_],q_)
        kc=15*xc/(2*PI); klo=15*(xc-D*hw)/(2*PI); row=[]
        for m in (0,1,2,3):
            for par in (0,1):
                f=2*m+par; c=arb(cs[m][par]); ls=list(range(m+par,L0+1,2)); nn=len(ls); y=[Yv[m][l-m] for l in ls]; dy=[Yd[m][l-m] for l in ls]; w=[2*QN[a][1]*r2[a]**m for a in range(NQ)]; Ut=[a+c*b for a,b in zip(val['U'],val['mu'])]
                F_=[[val['h'][a]*(l*(l+1))*y_[a]-val['h1'][a]*(r2[a]*d_[a]-m*tq[a]*y_[a])+m*m*val['eh'][a]*y_[a]-Ut[a]*y_[a] for a in range(NQ)] for l,y_,d_ in zip(ls,y,dy)]; A=ip(F_,y,w); lm=ls[-1]
                eD=2*nn*(E_['h']*lm*(lm+1)+E_['h1']*2*lm*(lm+1)+E_['eh']*m*m); keys=[k for k in pk if k[0]==f]
                if m==3: F2=F_; sl_=arb(0)   # S>=0 dropped
                else: pv=[[(cen(ps[k])*VM)[0,a] for a in range(NQ)] for k in keys]; ep=up(epsi[f]+mx(*[var(ps[k]) for k in keys])); sg=[Yv[m][sets[f][2][k[1]][1]-m] for k in keys]; M_=ip(sg,pv,w); M_=(M_+M_.transpose())*(arb(1)/2); assert chol_ok(M_)[0]; Mi=M_.inv(); Gm=ip(pv,y,w); Cc=Mi*Gm; PP=ip(pv,pv,w); N2=Mi*PP*Mi.transpose(); zz=sum((up(N2[i,i]).sqrt() for i in range(len(keys))),arb(0)); A=A+(Gm.transpose()*Cc)*(klo*noS); F2=arb_mat(F_)+(Cc.transpose()*arb_mat(pv))*(klo*noS); F2=[[F2[i,a] for a in range(NQ)] for i in range(nn)]; sl_=kM*arb(2).sqrt()*ep*(2*zz+zz*zz)
                e1=up((E_['U']+wU+c*(E_['mu']+wm)+eD+sl_+eh*(UR+c*muM))/(1-eh)); FY=ip(F2,y,w); GT=ip(F2,F2,w)-FY*FY.transpose(); L1=ls[-1]+2; beta=lo(lam0*L1*(L1+1)-UR-c*muM-e1); assert beta>0
                Q=A-GT*(1/beta); Q=arb_mat([[(Q[i,j]+Q[j,i])/2-(e1 if i==j else 0) for j in range(nn)] for i in range(nn)]); ww,vv=np.linalg.eigh(np.array([[fl_(Q[i,j]) for j in range(nn)] for i in range(nn)])); neg=int((ww<=0).sum())
                if neg: X=arb_mat([[arb(float(vv[i,j])) for j in range(neg)] for i in range(nn)]); Q=Q+X*X.transpose()*arb(200)
                ok=chol_ok(Q)[0] and neg<=[1,1,1,1,0,0,0,0][f]; allok=allok and ok; row.append((neg,ok,round(float(ww[neg]),3),round(float(e1),4)))
                if f==0:   # trial function, mean value zero up to the stated rest
                    ns=len(sg); sll=[sets[0][2][k[1]][1] for k in keys]; dsg=[Yd[0][l] for l in sll]; lz=sll[-1]*(sll[-1]+1)
                    if not XJ:
                        vj=lambda M_,j: [(arb_mat([[M_[j,l] for l in range(dU+2)]])*VM)[0,a] for a in range(NQ)]
                        for j in range(n): hj,Uj,mj=vj(pt['h'],j),vj(pt['U'],j),vj(pt['mu'],j); pj=[vj(ps[k],j) for k in keys]; XJ.append((ip([[hj[a]*r2[a]*d_[a] for a in range(NQ)] for d_ in dsg],dsg,w)-ip([[a*b for a,b in zip(g_,Uj)] for g_ in sg],sg,w),ip(sg,pj,w),ip([[a*b for a,b in zip(g_,mj)] for g_ in sg],sg,w),ip(sg,[mj],w)))
                    at=lambda i: sum((XJ[j][i]*(uc**j) for j in range(1,n)),XJ[0][i]); H=at(0)+at(1)*kc; MM=at(2); me=at(3); hf=lambda X_: np.array([[fl_(X_[i,j]) for j in range(X_.ncols())] for i in range(X_.nrows())]); H=(H+H.transpose())*(arb(1)/2); ze=[arb(float(a)) for a in lowest(hf(H),hf(MM),hf(me))]; ze[0]-=(sum((ze[i]*me[i,0] for i in range(ns)),arb(0))/me[0,0]).mid()
                    zv=arb_mat([[a] for a in ze]); n1=sum((abs(a) for a in ze),arb(0)); n2=sum((a*a for a in ze),arb(0)); sq_=lambda X_: (zv.transpose()*X_*zv)[0,0]; vq=vS=vM=ve=arb(0)
                    for j in range(1,n): vq+=dvj[j]*abs(sq_(XJ[j][0])); vS+=dvj[j]*abs(sq_(XJ[j][1])); vM+=dvj[j]*abs(sq_(XJ[j][2])); ve+=dvj[j]*abs((zv.transpose()*XJ[j][3])[0,0])
                    sS=abs(sq_(at(1))); qz=sq_(H)+vq+kM*vS+D*hw*15/(2*PI)*sS+(E_['U']+E_['h']*lz)*n2+kM*n1*n1*arb(2).sqrt()*epsi[0]; mz=sq_(MM); ma=mz+vM+E_['mu']*n2; rest=abs((zv.transpose()*me)[0,0])+ve+E_['mu']*arb(2).sqrt()*n2.sqrt()
                    ar_=2*PI*(2*sum((val['mu'][a]*QN[a][1] for a in range(NQ)),arb(0))); av=up(4*PI*(E_['mu']+wm)); alo,ahi=lo(ar_-av),up(ar_+av); ALO=alo if ALO is None else mn(ALO,alo); AHI=ahi if AHI is None else mx(AHI,ahi)
                    w1_=supW+kM*Lam; cc=rest*2*PI/alo; mm1=lo(-(qz+(2*w1_*up(ma).sqrt()*cc+w1_*cc**2)*10)/up(ma)); mu1=mm1 if mu1 is None else mn(mu1,mm1)
        Dc=2*PI*(2*sum((val['en'][a]*QN[a][1] for a in range(NQ)),arb(0))); tab.append((fl_(xc),fl_((ar_+kc*Dc)/(4*PI)-1-2*xc)))
        if worst is None: worst=row
        worst=[min(a,b,key=lambda r_:(r_[1],r_[2])) for a,b in zip(worst,row)]
    ok3=any(bool(v<0) for v in m3); P('m>=4: largest value for the shares 1, .8, .6, .4, .2: %s -> %s'%([round(fl_(v),2) for v in m3],ok3))
    P('sign count at %d sub-intervals: %s; worst per family (dimension, ok, lowest eigenvalue above c after all losses, loss): %s; trial function <= -%.4f'%(Ns,allok,worst,fl_(mu1)))
    # ---- Newton-Kantorovich with the worst constants of the cell, formulas of Sections 6 and 7 of the paper
    k=mx(*[abs(a) for a in G['k1']+G['k2']]); ar=lo(ALO).sqrt(); aru=up(AHI).sqrt(); c2=arb(cs[0][0]); w1=up(supW+2*k*eps0+kM*Lam); C0=1/lo(mn(mu1,c2)-2*k*eps0); assert bool(C0>0) and bool(G['xn'][0]>0) and bool(G['x2'][0]>0),'guards'; Km=mx(arb(0),-G['K'][0]); Lh=up(G['g'][1]*PI/2); lamc=up(sum((abs(lt[j,0]) for j in range(n)),arb(0)))
    om=up((C0*w1+1)/(ar*C0)); a1=C0; a7=(w1*a1+1)/ar; a3=1+w1*a1; a2=(a1*a3).sqrt(); a4=(a3**2+Km*a2**2).sqrt(); a6=(a4*(a4**2+k**2*a2**2).sqrt()/PI).sqrt(); a5=a1/ar+a6*Lh; ca=PI/2*G['x2'][1]/G['xn'][0]/G['x2'][0].sqrt(); gv=4*PI*arb('1.01'); r0n=up(eps0*aru+om*dV)
    def theta(r):
        e5,e6=a5*r,a6*r; e=mx(e5,e6); assert k*e<0.01 and e<0.01; Lip=ca*(e6+k*e5); assert Lip<0.05; il=Lip/(1-Lip)
        per=4*k**2*e6**2*a1+(2.1*k*a3*r+(2.5*kp+8*k**2*e6)*a2*r+8*k*e6**2*a4*r)*a5+(2.2*k*e5+1.7*e6**2)*a3+(3.3*kp*a1*r+4*k*a2*r+3.3*e6*a4*r)*a6
        cou=kM*a1*(2*k**2*e5*2*PI*arb('1.01')+2*k*(1+k*e5)*(gv+1.1*Lam)*e5+2.1*k*e5*gv+Lam*(3.2*(k*e5+e6)+1.1*il)+Lam*(4.5*k*e5+1.2*il)); mul=((lamc+a7*r)*2*k**2*e5+a7*r*2*k)*a1+a7*2.1*k*e5*aru+om*2.1*k*e5*a1*aru; return up(per+cou+mul)
    r=up(r0n*2)
    try: th=theta(r); good=bool(r0n+th*r<r and th<1)
    except AssertionError: th=arb(9); good=False
    Ru=largest(theta,r0n); beq=arb(min(o['G']['g'][0] for o in O)); b0u=arb_poly([p(arb(0)) for p in pb]); b0m=None
    for a in range(100): cc=b0u(arb_poly([(arb(2*a+1)/100-1).mid(),1])).coeffs(); v=lo(cc[0]-sum((abs(z)*(arb(1)/100)**i for i,z in enumerate(cc) if i),arb(0))); b0m=v if b0m is None else mn(b0m,v)
    mr=up(G['rho2'][1]/b0m**2); dl=k*a5*r+a6*r; Lip=ca*dl; il=Lip/(1-Lip); dH=a7*r+kM*(gv+1.1*Lam)*a5*r+eps0; d2=arb('1.1')*(mr-arb('0.5'))*dH+5*mr*kp*Lh*dl; d1_=dH+d2; loss=up(2.1*k*(d1_+d2)+(d1_+d2)**2+kM*(2*dl*gv+Lam*(3.2*dl+1.1*il))+12*dl*w1+kM*Lam*(3*il+10*dl)+9*dl); cmin=arb(min(min(v) for v in cs)); tr_ok=bool(loss<cmin/2) and bool(loss<arb('0.1')) and bool(mu1>3*loss)
    P('NK: C0 %.3f w1 %.2f volume defect %.1e |F(0)| %.2e r %.2e theta %.2e -> %s; contraction up to r=%.2e; rho ratio^2 %.4f min x.nu %.3f; index transfer loss %.1e -> %s'%(fl_(C0),fl_(w1),fl_(dV),fl_(r0n),fl_(r),fl_(th),good,Ru,fl_(mr),fl_(G['xn'][0]),fl_(loss),tr_ok))
    # enclosures of the energy of the saddle above the ball at the hundredths of the cell (between them B is monotone)
    dE=up((r0n+(a3+a1*w1+a7*ar*2+1)*2*r)*(a1*r)*2+lamc*dV); Bt_=[]
    for h_ in range(60,100):
        xq=arb(h_)/100; uq=(xq-x0)/D
        if not (uq>=-1 and uq<=1): continue
        pw=arb_mat([[uq**j for j in range(n)]]); vv_=[[((pw*pt[k_])*VM)[0,a] for a in range(NQ)] for k_ in ('mu','en')]; ii=[2*PI*(2*sum((v_[a]*QN[a][1] for a in range(NQ)),arb(0))+arb(0,up(2*E_[k_]))) for v_,k_ in zip(vv_,('mu','en'))]; Bq=(ii[0]+15*xq/(2*PI)*ii[1]+arb(0,dE))/(4*PI)-1-2*xq; Bt_.append('%.2f: %s'%(h_/100,Bq.str(12)))
    P('energy of the saddle above the ball, enclosures: '+'; '.join(Bt_)); fin=allok and ok3 and good and tr_ok; al=[fl_(a) for a in (a1,a2,a3,a4,a5,a6,a7)]
    if not fin: print('NOT PROVED: sign count %s, m>=4 %s, contraction %s, index transfer %s'%(allok,ok3,good,tr_ok))
    print('RESULT cell %s [%.8f, %.8f] %s'%(c_['id'],fl_(x0-D),fl_(x0+D),'OK' if fin else 'FAIL'),'GLUE',json.dumps(dict(ends=[names[N],names[0]],alpha=al,r=fl_(r),R=Ru)),flush=True); return fin
if __name__=='__main__': join(sys.argv[1],sys.argv[2],**dict(a.split('=') for a in sys.argv[3:]))
