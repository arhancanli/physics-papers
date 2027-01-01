# Given x (superfluid weight at T=0), the scattering strength is fixed. This program gives the residual heat y, Tc/gap and the jump of C/T at Tc
# (units of the normal value) without any free number. Born scatterers on the Fermi line, separable pairing, weak coupling.
import numpy as np, sys, resource
sys.path.insert(0,__file__.rsplit('/',1)[0] if '/' in __file__ else '.')      # usage: heat_jump.py [figure.pdf]
import line as F
def psi(z):                                     # digamma
    r=0.*z
    for k in range(12): r=r-1/(z+k)
    z=z+12; return r+np.log(z)-1/(2*z)-1/(12*z**2)+1/(120*z**4)-1/(252*z**6)
def points(mix,n,S_,C_):                         # point scatterers: effective rate q(g) and the rank-one part of the Hessian
    g=n@C_; q=sum(a/(1-u*(1-g*g)) for a,u in mix); dq=sum(a*2*u*g/(1-u*(1-g*g))**2 for a,u in mix); return q*g,(q-dq*g)*S_*n
def jump(L,G,control=False,mix=()):              # mix = [(rate, sin^2 of the phase shift), ...]
    W=L.W*G; n=L.n; D=L.D; D2=n@D**2; q=np.sqrt(n); gs=sum(a for a,_ in mix); C=np.diag(W@n+gs)-W*q[:,None]*q; lam,U=np.linalg.eigh(C); d=(U.T@(q*D))**2; J=0.; sc=1+G+gs; th=np.arctan(D/(3*sc))
    for t,w in zip(F.x_[::-1],F.w_[::-1]):       # gap equation at T=0, minus <D^2>/(o^2+1)^(1/2)
        o=sc*t*t/(1-t)
        for _ in range(60):
            S_,C_=np.sin(th),np.cos(th); df=th[:,None]-th; Cn=W*np.cos(df)*n; qg,ro=points(mix,n,S_,C_); r=(o+qg)*S_-D*C_+(W*np.sin(df))@n; st=np.linalg.solve(np.diag((o+qg)*C_+D*S_+Cn.sum(1))-Cn-np.outer(S_,ro),r); th=th-st
            if abs(st).max()<1e-12: break
        J+=sc*w*(2*t-t*t)/(1-t)**2*(n@(D*np.sin(th))-D2/np.sqrt(o*o+1))
    f=lambda T:-(d@psi(.5+lam/(2*np.pi*T)))-D2*np.log(4*np.pi*T)-J
    lo,hi=1e-5,2.
    for _ in range(80): m=np.sqrt(lo*hi); lo,hi=(m,hi) if f(m)>0 else (lo,m)
    T=lo; z=lam/(2*np.pi*T); h=1e-4; a=D2-d@(z*(psi(.5+z+h)-psi(.5+z-h))/2/h); B=0.
    for k in range(120):
        o=np.pi*T*(2*k+1); t=(U@((U.T@(q*D))/(o+lam)))/q; B+=2*np.pi*T*(-o*(n@t**4)/24+n@(D*t**3)/6-(n@(W*(t[:,None]-t)**4)@n)/48-sum(a_*((n@t**4)/24+(1-2*u)*(n@t**2)**2/8) for a_,u in mix))
    if control:                                 # quartic coefficient again, from the gap equation at a small finite gap
        e=.03; B2=0.
        for k in range(120):
            o=np.pi*T*(2*k+1); t=(U@((U.T@(q*D))/(o+lam)))/q; th=e*t
            for _ in range(60):
                S_,C_=np.sin(th),np.cos(th); df=th[:,None]-th; Cn=W*np.cos(df)*n; qg,ro=points(mix,n,S_,C_); r=(o+qg)*S_-e*D*C_+(W*np.sin(df))@n; st=np.linalg.solve(np.diag((o+qg)*C_+e*D*S_+Cn.sum(1))-Cn-np.outer(S_,ro),r); th=th-st
                if abs(st).max()<1e-14: break
            B2+=2*np.pi*T*(n@(D*t)-n@(D*np.sin(th))/e)/(4*e*e)
        return B,B2
    return T,3/np.pi**2*a*a/(8*B*T*T)
XS=(.284,.32,.357); J0,DJ=.59,.05               # x of the crystal (two normal-state masses and the middle); measured jump, arXiv:2609.01213
def curves(L,Gs,mix=()):
    R=[]
    for G in Gs: x,y=L.xy(G,mix); T,j=jump(L,G); R.append((x,y,1/T,j))
    R=np.array(R); return R[np.argsort(R[:,0])]
at=lambda R,x,k:float(np.interp(x,R[:,0],R[:,k]))
if __name__=='__main__':
    band=F.tl2201(); Gs=np.geomspace(.12,6,16); keep={}
    for six in (None,.12):
        L=F.Line(band,F.point,six); E=F.Line(band,F.tl_dopants,six); T,j=jump(L,1e-7); n,D=L.n,L.D
        print('GAP %s: clean gap/Tc %.3f, clean jump %.3f (formula %.3f)'%('cos kx - cos ky' if six is None else 'cos 2f + .12 cos 6f',1/T,j,12/(7*1.2020569)*(n@D**2)**2/(n@D**4)))
        b=jump(E,1.,True); print('  control, quartic coefficient from two formulas: %.6f %.6f'%b)
        R=curves(E,Gs,((.2/54,1.),)); print('  dopants + 0.2 K unitary  ',' | '.join('x=%.3f y=%.3f'%(x,at(R,x,1)) for x in XS))
        U=np.array([L.xy(1e-9,[(g,1.)]) for g in np.geomspace(.02,2,16)]); U=U[np.argsort(U[:,0])]; print('  point, unitary           ',' | '.join('x=%.3f y=%.3f'%(x,np.interp(x,U[:,0],U[:,1])) for x in XS),flush=True)
        M=[]; sh=(0.,.25,.5,.75,1.); W0,W1=E.W,L.W
        for s in sh: E.W=(1-s)*W0+s*W1; M.append(curves(E,Gs)); print('  weak, share of points %.2f'%s,' | '.join('x=%.3f y=%.3f gap/Tc=%.2f jump=%.3f'%(x,at(M[-1],x,1),at(M[-1],x,2),at(M[-1],x,3)) for x in XS),flush=True)
        for x in XS:
            js=np.array([at(m,x,3) for m in M]); ys=np.array([at(m,x,1) for m in M]); print('  x=%.3f: jump %.2f, %.2f, %.2f gives share of points %s and residual heat y = %s'%(x,J0+DJ,J0,J0-DJ,*[['%.2f'%np.interp(q,js[::-1],np.array(v)[::-1]) for q in (J0+DJ,J0,J0-DJ)] for v in (sh,ys)]))
        if six is not None:                     # the same with point scatterers of 45 and 90 degrees instead of weak ones
            E.W=W0; PR=[float(np.interp(J0,[at(m,.32,3) for m in M][::-1],[at(m,.32,1) for m in M][::-1]))]; print('  control, quartic coefficient with points of 45 and 90 degrees: %s'%' '.join('%.6f %.6f |'%jump(E,.7,True,((.3,u),)) for u in (.5,1.)))
            for u in (.5,1.):
                M2=[M[0]]
                for s in (.06,.15,.3,.6):
                    R=[]
                    for G in np.geomspace(.5,4.5,8)*(1-s*(.75 if u==1. else .55)): m=((G*s,u),); x,y=E.xy(G*(1-s),m); T,j=jump(E,G*(1-s),mix=m); R.append((x,y,1/T,j))
                    M2.append(np.array(sorted(R)))
                for x in XS:
                    js=np.array([at(m,x,3) for m in M2]); ys=np.array([at(m,x,1) for m in M2]); val=lambda q,v:float(np.interp(q,js[::-1],v[::-1],left=np.nan)); print('  extra points, sigma=%.1f, x=%.3f: shares 0,.06,.15,.3,.6: y'%(u,x),np.round(ys,3),'jump',np.round(js,3),'| y at jump %.2f, %.2f, %.2f: %.3f %.3f %.3f'%(J0+DJ,J0,J0-DJ,val(J0+DJ,ys),val(J0,ys),val(J0-DJ,ys)),flush=True)
                    if x==.32: PR.append(val(J0,ys))
        keep[six]=(M[0],M[-1],U)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
    if len(sys.argv)>1:
        import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
        A,B,U=keep[.12]; f,(a,b)=plt.subplots(1,2,figsize=(8.6,4.5)); g=np.linspace(.03,.9,300); lo=np.interp(g,B[:,0],B[:,1]); hi=np.interp(g,U[:,0],U[:,1]); k=(g>=max(B[0,0],U[0,0]))&(g<=min(B[-1,0],U[-1,0]))
        a.fill_between(g[k],lo[k],hi[k],color='#cfe0f3',label='any mixture of point scatterers (lens)'); a.plot(U[:,0],U[:,1],color='#1f4e8c',lw=1.2); a.plot(B[:,0],B[:,1],color='#1f4e8c',lw=1.2,ls='--'); a.plot(A[:,0],A[:,1],color='#c05a00',lw=1.8,label='Cu on Tl, published potentials'); a.text(.47,.55,'unitary',color='#1f4e8c',fontsize=8); a.text(.50,.215,'weak',color='#1f4e8c',fontsize=8)
        a.errorbar([.32],[.50],xerr=[[.064],[.073]],yerr=[[.1],[.1]],fmt='s',color='.45',ms=5,capsize=2,label='heat of polycrystals, x of a crystal'); ys=[]
        a.errorbar([.32],[.245],xerr=[[.064],[.073]],fmt='D',mfc='white',color='k',ms=5,capsize=2,label='heat calculated by Maiti et al. for 25 K')
        for z,m in zip(PR,('v','d','^')): a.plot([.32],[z],m,color='#2a8a3a',mec='w',mew=.6,ms=7,zorder=6,label={'v':'asked for by the jump: extra weak','d':'   extra of 45 degrees','^':'   extra unitary'}[m])
        a.set_xlim(0,.8); a.set_ylim(0,1); a.set_xlabel('x = superfluid weight / normal Drude weight'); a.set_ylabel('y = residual / normal heat coefficient'); a.legend(fontsize=7,loc='upper center',bbox_to_anchor=(.5,-.17),ncol=2,frameon=False); a.set_title('(a) residual heat',fontsize=9)
        b.plot(A[:,0],A[:,3],color='#c05a00',lw=1.8,label='Cu on Tl, published potentials'); b.plot(B[:,0],B[:,3],color='#1f4e8c',ls='--',lw=1.2,label='weak point scatterers'); b.errorbar([.32],[J0],xerr=[[.064],[.073]],yerr=[[DJ],[DJ]],fmt='o',color='k',ms=5,capsize=2,label='measured jump, x of a crystal'); b.set_xlim(0,.8); b.set_ylim(0,1); b.set_xlabel('x = superfluid weight / normal Drude weight'); b.set_ylabel('jump of C/T at $T_c$ / normal value'); b.legend(fontsize=7,loc='lower right',frameon=False); b.set_title('(b) heat jump',fontsize=9)
        f.tight_layout(); f.savefig(sys.argv[1],metadata={'CreationDate':None})
