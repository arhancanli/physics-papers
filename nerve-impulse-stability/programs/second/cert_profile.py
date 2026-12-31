# Part A (interval arithmetic, python-flint): existence of the pulse as a boundary value problem.
# Unknowns: states at all block points and K together; Newton operator with an approximate inverse of the whole system, componentwise (Krawczyk/Brouwer). No shooting in K, no sides.
import sys,os; D=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,D)
from flint import arb,arb_series as S,arb_mat,ctx; import time
from hh_bvp import *
ctx.prec=80; Q=lambda a,b=1:arb(a)/b
PHI=arb(3)**Q(61,50); cGK,cGN,cGL,cEK,cEN,cEL=arb(36),arb(120),Q(3,10),arb(-12),arb(115),Q(10613,1000)
up=lambda a:float(a.abs_upper())*(1+1e-15)+1e-300; B0=lambda r:arb(0,r)
FAC=[arb(1)]; 
for i in range(1,40): FAC.append(FAC[-1]*i)
def psis(x,der=False):
    c=[x[i] for i in range(x.length())]
    if float(c[0].abs_lower())>.4:
        e=x.exp(); d=e-1; f=x/d; return (f,(d-x*e)/(d*d)) if der else f
    R=sum((a.abs_upper() for a in c),arb(0)).abs_upper(); n=ctx.cap; k=28; f=S([1/FAC[k+1]]); g=S([Q(k)/FAC[k+1]])
    for j in range(k-1,-1,-1):
        f=f*x+1/FAC[j+1]
        if der and j>=1: g=g*x+Q(j)/FAC[j+1]
    t=up(R**(k+1)/FAC[k+2]*R.exp()); f=f+S([B0(t)]*n)
    if not der: return 1/f
    g=g+S([B0(up(R**k/FAC[k+1]*R.exp()))]*n); u=1/f; return u,-g*u*u
def ratesS(V,der=False):
    x=(10-V)/10; y=(25-V)/10; b=[(-V/80).exp()/8,4*(-V/18).exp(),1/(((30-V)/10).exp()+1)]; ah=Q(7,100)*(-V/20).exp()
    if not der: return [psis(x)/10,psis(y),ah],b
    f,d=psis(x,True); f2,d2=psis(y,True); return [f/10,f2,ah],b,[-d/100,-d2/10,-ah/20],[-b[0]/80,-b[1]/18,b[2]*(1-b[2])/10]
def Gs(V,n,m,h): return cGK*n*n*n*n*(V-cEK)+cGN*m*m*m*h*(V-cEN)+cGL*(V-cEL)
def fieldS(X,K):
    V,P,n,m,h=X; a,b=ratesS(V); return [P,K*(P+Gs(V,n,m,h))]+[PHI*(a[i]-(a[i]+b[i])*w) for i,w in enumerate((n,m,h))]
def coefS(X):  # g,G_i,gam_i,F_i
    V,P,n,m,h=X; a,b,da,db=ratesS(V,True); n3=n*n*n; m2=m*m; w=(n,m,h)
    return [cGK*n3*n+cGN*m2*m*h+cGL,4*cGK*n3*(V-cEK),3*cGN*m2*h*(V-cEN),cGN*m2*m*(V-cEN)]+[PHI*(a[i]+b[i]) for i in range(3)]+[PHI*(da[i]-(da[i]+db[i])*w[i]) for i in range(3)]
def taylor(x0,K,h,p):
    X=[S([x]) for x in x0]
    for j in range(1,p+1):
        ctx.cap=j; f=fieldS(X,K); ctx.cap=j+1; X=[S([x0[i]])+(h*f[i]).integral() for i in range(5)]
    return X
DS=np.array([1.,10.,.01,.01,.01,1.])
def Jmats(X,K,n,h):
    ctx.cap=n; c=coefS(X); s=X[1]+Gs(X[0],*X[2:]); Z=arb(0); out=[]
    for l in range(n):
        q=lambda u:h*u[l]; J=[[Z]*5 for _ in range(5)]; J[0][1]=h if l==0 else Z; J[1][0]=q(K*c[0]); J[1][1]=h*K if l==0 else Z
        for i in range(3): J[1][2+i]=q(K*c[1+i]); J[2+i][0]=q(c[7+i]); J[2+i][2+i]=-q(c[4+i])
        out.append((arb_mat(J),q(s)))
    return out,c
def varcoef(Jm,F0,n):  # Taylor coefficients of the 5x6 variational matrix
    F=[F0]
    for j in range(n):
        T=Jm[0][0]*F[j]
        for l in range(1,j+1): T=T+Jm[l][0]*F[j-l]
        T[1,5]=T[1,5]+Jm[j][1]; F.append(T*(arb(1)/(j+1)))
    return F
def tube(x,K,h):  # a-priori enclosure on [0,h]
    ctx.cap=1; I=arb(.5,.5); f=fieldS([S([a]) for a in x],K); B=[x[i]+I*h*f[i][0] for i in range(5)]
    for it in range(25):
        W=[b+B0(.15*float(b.rad())+1e-9*DS[i]) for i,b in enumerate(B)]; f=fieldS([S([a]) for a in W],K); N=[x[i]+I*h*f[i][0] for i in range(5)]
        if all(W[i].contains(N[i]) for i in range(5)): return N
        B=[W[i].union(N[i]) for i in range(5)]
    raise ArithmeticError('no a-priori enclosure')
PC,PJ=14,6
def block(xc,r,K0,rK,cells,ctil,hs):
    # flow of the float point xc with K0 over the cells; derivative on the box xc+-r, K0+-rK; coefficient errors on each cell
    x=[arb(float(a)) for a in xc]; rb=arb_mat(6,1,[B0(float(a)) for a in r]+[B0(rK)]); Kc=arb(K0); Kb=arb(K0,rK); J=arb_mat([[arb(int(i==j)) for j in range(6)] for i in range(5)]); eps=[];ends=[]
    for (H,c0,c1) in cells:
        m=max(1,int(np.ceil(H/hs-1e-9))); h=arb(H)/m; c2=np.zeros(10)
        for q in range(m):
            d=J*rb; bx=[x[i]+d[i,0] for i in range(5)]
            B=tube(bx,Kb,h); T=taylor(x,Kc,h,PC); TB=taylor(B,Kb,h,PC+1); x=[sum((T[i][j] for j in range(PC+1)),arb(0))+TB[i][PC+1] for i in range(5)]
            Tb=taylor(bx,Kb,h,PJ-1); Jb,_=Jmats(Tb,Kb,PJ,h); JB,cB=Jmats([S([t[j] for j in range(PJ+1)]) for t in TB],Kb,PJ+1,h)
            M=JB[0][0]; nrm=max(max(sum(up(M[a,b])*DS[b]/DS[a] for b in range(5)) for a in range(5)),0.)+up(JB[0][1])/DS[1]; g=float(np.expm1(nrm))*(1+1e-12)
            I6=arb_mat([[arb(int(i==j)) for j in range(6)] for i in range(5)]); FB=arb_mat([[arb(int(i==j))+B0(g*DS[i]/DS[j]) for j in range(6)] for i in range(5)])
            F=varcoef(Jb,I6,PJ); Fr=varcoef(JB,FB,PJ+1)[PJ+1]; ph=Fr
            for f in F: ph=ph+f
            # chain rule: total derivative (state part times old, plus K column)
            N=arb_mat([[ph[a,b] for b in range(5)] for a in range(5)])*J
            for a in range(5): N[a,5]=N[a,5]+ph[a,5]
            J=N; ctx.cap=3; c2=np.maximum(c2,[2*up(cB[i][2]/h**2) for i in range(10)])
        d=J*rb; bx=[x[i]+d[i,0] for i in range(5)]; ctx.cap=1; ce=coefS([S([a]) for a in bx]); e1=np.array([up(ce[i][0]-arb(float(c1[i]))) for i in range(10)]); eps.append((c2*H*H/8*(1+1e-12),e1)); ends.append(bx)
    return x,J,eps,ends
def fl(A,r,c): return np.array([[float(A[i,j].mid()) for j in range(c)] for i in range(r)]),np.array([[float(A[i,j].rad())*(1+1e-9)+abs(float(A[i,j].mid()))*2.3e-16 for j in range(c)] for i in range(r)])
def restarb():
    V=arb(float(rest(float(cGN.mid()))[0])); 
    for it in range(4):   # interval Newton for the rest potential
        def Gd(v):
            ctx.cap=2; v=S([v,1]); a,b=ratesS(v); return Gs(v,*[a[i]/(a[i]+b[i]) for i in range(3)])
        c=arb(V.mid()); W=arb(c.mid(),1e-6 if it==0 else float(V.rad())*2+1e-22); N=c-Gd(c)[0]/Gd(W)[1]; assert W.contains(N); V=N
    ctx.cap=1; a,b=ratesS(S([V])); return [V,arb(0)]+[(a[i]/(a[i]+b[i]))[0] for i in range(3)]
def endframe(R,K0,rK):
    A=jac(np.array([float(x) for x in R]),K0,float(PHI),float(cGN.mid())); e,Rv=np.linalg.eig(A); i=np.argmax(e.real); cols=[Rv[:,i].real/abs(Rv[0,i])]; ex=[e[i].real]
    for j in np.argsort(e.real):
        if j==i: continue
        if abs(e[j].imag)<1e-9: v=Rv[:,j].real; cols.append(v/np.abs(v/DS[:5]).max()); ex.append(e[j].real)
        elif e[j].imag>0: v=Rv[:,j]; v=v/np.abs(v/DS[:5]).max(); cols+=[v.real,v.imag]; ex+=[e[j].real]*2
    T=np.array(cols).T; return T,np.linalg.inv(T),ex
def endlemma(R,Ti,K,ra,ry):
    # box |a|<=ra, |y|_2<=ry: isolating block and cones; returns Lipschitz constants of W^u, W^s graphs and coefficient ranges
    Th=arb_mat([[arb(float(v)) for v in row] for row in Ti]); T=Th.inv(); z=arb_mat(5,1,[B0(ra)]+[B0(ry)]*4); d=T*z; X=[R[i]+d[i,0] for i in range(5)]
    J,c=Jmats([S([a]) for a in X],K,1,arb(1)); M=Th*J[0][0]*T; mu=float(M[0,0].lower()); al=np.sqrt(sum(up(M[0,j])**2 for j in range(1,5))); be=np.sqrt(sum(up(M[j,0])**2 for j in range(1,5)))
    Y=np.array([[float(((M[i,j]+M[j,i])/2).mid()) for j in range(1,5)] for i in range(1,5)]); Yr=np.array([[float(((M[i,j]+M[j,i])/2).rad()) for j in range(1,5)] for i in range(1,5)]); ks=-(np.linalg.eigvalsh(Y).max()+np.linalg.norm(Yr)+1e-12)
    g=mu+ks; Lu=1.01*be/g+1e-30; Ls=1.01*al/g+1e-30; ok=ks>0 and Lu*g>be+al*Lu**2 and Ls*g>al+be*Ls**2 and mu*ra>al*ry and ks*ry>be*ra
    return ok,mu,ks,Lu,Ls,[c[i][0] for i in range(10)]
def main(damage=None,save=True,grid=None,group=4):
    global cGN
    t0=time.time(); gf=grid or D+'/data/grid_%s.npy'%PULSE
    x=np.load(gf); f=np.load(D+'/data/%s.npz'%PULSE); col=Col(f['x'],int(f['p'])); X=col.ev(f['X'],x); K0=float(f['K'])
    if damage=='speed': K0=K0*1.01      # control: centre with a speed parameter one per cent too large
    if damage=='sodium': cGN=arb(60)   # control: equations with half the sodium conductance, centre unchanged
    phi=float(f['phi']); cc=coef(X[0],X[2:],phi); ct=np.concatenate([[cc[0]],cc[1],cc[2],cc[3]]); n=len(x)
    starts=[0]
    while True:
        j=starts[-1]+1
        while j<n-1 and j-starts[-1]<group and x[j+1]-x[starts[-1]]<=.41: j+=1
        if j>=n-1: break
        starts.append(j)
    M=len(starts); k0=int(np.argmin(np.abs(x[starts]))); idx=starts+[n-1]; Xc=X[:,idx].T.copy(); N=5*(M+1)+1; V0=Xc[k0,0]
    R=restarb(); T,Ti,ex=endframe(R,K0,0.); z0=Ti@(Xc[0]-np.array([float(a) for a in R])); z1=Ti@(Xc[-1]-np.array([float(a) for a in R])); print('nodes',n,'blocks',M,'unknowns',N,'exponents',np.round(ex,4)); print('end coordinates left a %.2e y %.1e; right a %.1e |y| %.2e'%(z0[0],np.abs(z0[1:]).max(),z1[0],np.linalg.norm(z1[1:])))
    rK=CFG['rK']; rg=np.outer(CFG['base']+1e-3*np.exp(-.82*ex[0]*(x[-1]-x[idx])),DS[:5]); ra=2*abs(z0[0])+3*np.abs(Ti[0])@rg[0]; Kb=arb(K0,rK)
    okL=endlemma(R,Ti,Kb,ra,2e-3*ra+1e-9); ry=1.3*np.linalg.norm(z1[1:])+1.01*np.linalg.norm(np.abs(Ti[1:])@rg[-1]); okR=endlemma(R,Ti,Kb,.5*ry,ry); print('left end lemma',okL[0],'mu %.4f ks %.4f Lu %.2e'%(okL[1],okL[2],okL[3])); print('right end lemma',okR[0],'mu %.4f ks %.4f Ls %.2e'%(okR[1],okR[2],okR[4]))
    ref=[]; J=[];Jr=[];Fc=np.zeros(N);epsc=np.zeros((n-1,10));nod=np.zeros((n,10))
    for b,s in enumerate(starts):
        e=idx[b+1]; cells=[(float(x[j+1]-x[j]),ct[:,j],ct[:,j+1]) for j in range(s,e)]
        hs=CFG['hs'] if x[s]<2.5 else .02
        while True:
            try: y,Jb,eps,ends=block(Xc[b],rg[b],K0,rK,cells,ct,hs); break
            except ArithmeticError as err:
                hs/=2; ref.append((b,round(float(x[s]),3),hs))
                if hs<1e-4: print('block',b,'x',x[s],'state',Xc[b],'radius',rg[b],err); sys.exit(1)
        m,r=fl(Jb,5,6); J.append(m);Jr.append(r); d=[arb(float(Xc[b+1][i]))-y[i] for i in range(5)]
        Fc[5*b:5*b+5]=[up(a) for a in d]; 
        for q,j in enumerate(range(s,e)): epsc[j]=eps[q][0]; nod[j+1]=np.maximum(nod[j+1],eps[q][1])
        # block points themselves
        ctx.cap=1; ce=coefS([S([arb(float(Xc[b][i]),float(rg[b][i]))]) for i in range(5)]); nod[s]=np.maximum(nod[s],[up(ce[i][0]-arb(float(ct[i,s]))) for i in range(10)])
    ce=coefS([S([arb(float(Xc[-1][i]),float(rg[-1][i]))]) for i in range(5)]); nod[-1]=np.maximum(nod[-1],[up(ce[i][0]-arb(float(ct[i,-1]))) for i in range(10)])
    print('refined blocks',len(ref),ref[:4],ref[-4:]); print('flows done %.0f s, largest defect %.1e'%(time.time()-t0,Fc.max()),flush=True)
    A=np.zeros((N,N)); m5=5*M
    for b in range(M): A[5*b:5*b+5,5*b:5*b+5]=-J[b][:,:5]; A[5*b:5*b+5,5*b+5:5*b+10]=np.eye(5); A[5*b:5*b+5,-1]=-J[b][:,5]
    A[m5:m5+4,:5]=Ti[1:]; A[m5+4,5*M:5*M+5]=Ti[0]; A[m5+5,5*k0]=1.; C=np.linalg.inv(A)
    v=np.append(rg.ravel(),rK); th=arb_mat([[arb(float(q)) for q in row] for row in Ti]); zl=th*arb_mat(5,1,[arb(float(Xc[0][i]))-R[i] for i in range(5)]); zr=th*arb_mat(5,1,[arb(float(Xc[-1][i]))-R[i] for i in range(5)])
    aL=up(zl[0,0])+np.abs(Ti[0])@rg[0]; yR=np.sqrt(sum((up(zr[i,0])+np.abs(Ti[i])@rg[-1])**2 for i in range(1,5))); yL=np.sqrt(sum((up(zl[i,0])+np.abs(Ti[i])@rg[0])**2 for i in range(1,5)))
    for i in range(4): Fc[m5+i]=up(zl[i+1,0])+okL[3]*aL
    Fc[m5+4]=up(zr[0,0])+okR[4]*yR
    inside=aL<=ra and yR<=ry and okL[3]*aL<=2e-3*ra+1e-9 and okR[4]*yR<=.5*ry
    rad=np.zeros(N); 
    for b in range(M): rad[5*b:5*b+5]=Jr[b]@np.append(v[5*b:5*b+5],rK)
    E=np.abs(np.eye(N)-C@A)@v+3e-13*(np.abs(C)@(np.abs(A)@v)); new=(np.abs(C)@(Fc+rad)+E)*(1+1e-9)
    ratio=(new/v).max(); contr=(np.abs(np.eye(N)-C@A)@v/v).max(); print('largest new radius / old radius %.3e at %d; |I-CA| weighted %.1e; ends inside %s'%(ratio,np.argmax(new/v),contr,inside)); good=ratio<1 and contr<1 and inside and okL[0] and okR[0]
    print('RESULT existence:', 'PROVED' if good else 'REFUSED','K in %.15f +- %.2e; V error at nodes <= %.1e (z<19)'%(K0,new[-1],new[:-1].reshape(-1,5)[x[idx]<19,0].max()))
    # coefficient errors on cells: interpolation + larger nodal error; tails against rest
    cell=(epsc+np.maximum(nod[1:],nod[:-1]))*(1+1e-9)
    tl=endlemma(R,Ti,Kb,aL,okL[3]*aL+1e-30)[5]; tr=endlemma(R,Ti,Kb,okR[4]*yR+1e-30,yR)[5]; gn=float(cGN.mid()); r0=rest(gn); cr=coef(r0[0],r0[2:],phi,gn); cr=np.concatenate([[cr[0]],cr[1],cr[2],cr[3]])
    eL=np.array([up(tl[i]-arb(float(cr[i]))) for i in range(10)]); eR=np.array([up(tr[i]-arb(float(cr[i]))) for i in range(10)])
    print('coefficient errors: max over cells',' '.join('%.1e'%q for q in cell.max(0)),'\n   right tail',' '.join('%.1e'%q for q in eR))
    if save and good: np.savez(D+'/data/profile_cert%s.npz'%CFG['tag'],x=x,c=ct,rest=cr,eps=cell,eL=eL,eR=eR,K=K0,rK=new[-1])
    print('time %.0f s peak %.0f MB'%(time.time()-t0,peak())); return good
if __name__=='__main__':
    d=sys.argv[1] if len(sys.argv)>1 else None; assert d in (None,'speed','sodium')
    if d: print('CONTROL, must be refused:',d)
    sys.exit(0 if main(d,save=d is None) else 3)
