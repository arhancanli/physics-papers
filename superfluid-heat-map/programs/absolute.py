# Second program, written without the others: fixed-point iteration (not Newton) for the angles at all frequencies at once, dopant potentials with and
# without the tabulated changes of hopping, point scatterers of any phase shift (sigma = sin^2), jump of C/T at Tc.
# Part 1: overdoped Tl2Ba2CuO6 with the published number of dopants, no fitted number. Part 2: residual heat that goes with a given superfluid weight and
# a given jump when the extra scatterers are weak, of 45 degrees, or unitary. numpy and scipy, about two minutes, below 100 MB.
import numpy as np, sys, resource
from scipy.special import digamma, polygamma
from scipy.optimize import brentq
from scipy.interpolate import PchipInterpolator as PI
pi=np.pi; cos,sin=np.cos,np.sin
t=181.25; B=[z/t for z in (243.8,-725,302,15.9,-80.5,3.4)]
def eps(x,y): m,a,b,c,d,e=B; return m+a/2*(cos(x)+cos(y))+b*cos(x)*cos(y)+c/2*(cos(2*x)+cos(2*y))+d/2*(cos(2*x)*cos(y)+cos(x)*cos(2*y))+e*cos(2*x)*cos(2*y)
def grad(x,y):
    m,a,b,c,d,e=B; f=lambda x,y:-a/2*sin(x)-b*sin(x)*cos(y)-c*sin(2*x)-d/2*(2*sin(2*x)*cos(y)+sin(x)*cos(2*y))-2*e*sin(2*x)*cos(2*y); return f(x,y),f(y,x)
N=200; ph=(np.arange(N)+.5)*2*pi/N; s0=np.sign(eps(pi,pi)); R=[]
for p in ph:
    g=lambda r:eps(pi+r*cos(p),pi+r*sin(p)); r=np.linspace(.1,pi,400); k=np.argmax(np.sign(g(r))!=s0); R.append(brentq(g,r[k-1],r[k]))
R=np.array(R); X,Y=pi+R*cos(ph),pi+R*sin(ph); vx,vy=grad(X,Y); w=R/abs(vx*cos(ph)+vy*sin(ph)); N0=w.sum()*(2*pi/N)/(4*pi**2); n=w/w.sum(); v=vx; v2=n@v**2
kx,ky,px,py=X[:,None],Y[:,None],X[None],Y[None]; qx,qy=kx-px,ky-py
near=.15572+.0775*2*(cos(qx)+cos(qy))+.06697*4*cos(qx)*cos(qy)
far=.1005*4*cos(qx/2)*cos(qy/2)+.03729*4*(cos(qx/2)*cos(1.5*qy)+cos(1.5*qx)*cos(qy/2))
dn=-.00915*2*(cos(kx)+cos(ky)+cos(px)+cos(py))-.00739*4*(cos(qx)*(cos(ky)+cos(py))+cos(qy)*(cos(kx)+cos(px)))-.00288*4*(cos(kx)*cos(ky)+cos(px)*cos(py))
def far3():                                       # change of hopping between a corner of the plaquette and a next site, sum over all pairs
    S=0; c=[(a,b) for a in(.5,-.5) for b in(.5,-.5)]
    for a,b in c:
        for (A,C) in ((a,3*b),(3*a,b)): S=S+cos(kx*a+ky*b-px*A-py*C)+cos(kx*A+ky*C-px*a-py*b)
    return -.00283*S
def far1():
    S=0
    for (a,b),(A,C) in [((x,y),(x,-y)) for x in(.5,-.5) for y in(.5,-.5)]+[((x,y),(-x,y)) for x in(.5,-.5) for y in(.5,-.5)]: S=S+cos(kx*a+ky*b-px*A-py*C)
    return -.00645*S-.00089*sum(cos(kx*a+ky*b+px*a+py*b) for a in(.5,-.5) for b in(.5,-.5))
df=far1()+far3()
def Wabs(sg,nc=.15): return pi*N0*nc*((near+sg*dn)**2+(far+sg*df)**2)      # unit |t|
P=np.ones((N,N))
def gap(al): f=np.arctan2(Y-pi,X-pi); D=cos(2*f)+al*cos(6*f); return D/abs(D).max()
xg,wg=np.polynomial.legendre.leggauss(40); xg=(xg+1)/2; wg=wg/2
def state(D,W,pts):                               # W in units of the gap; pts=[(G,sigma)]
    Wn=W*n; sc=1+(Wn.sum(1)@n)+sum(G for G,_ in pts); om=np.r_[0.,sc*xg**2/(1-xg)]; dw=np.r_[0.,sc*wg*(2*xg-xg**2)/(1-xg)**2]
    th=np.arctan2(D[:,None]*np.ones(len(om)),om+.3*sc)
    for it in range(40000):
        C,S=cos(th),sin(th); g=n@C; q=sum(G/(1-u*(1-g*g)) for G,u in pts) if pts else 0.
        a=om+Wn@C+q*g; b=D[:,None]+Wn@S; new=np.arctan2(b,a); e=abs(new-th).max(); th=new
        if e<1e-11: break
    x=0.; 
    for j in range(1,len(om)):
        S,C=sin(th[:,j]),cos(th[:,j]); d=th[:,j][:,None]-th[:,j]; A=Wn*cos(d); g=n@C; q=sum(G/(1-u*(1-g*g)) for G,u in pts) if pts else 0.
        M=np.diag(om[j]*C+D*S+A.sum(1)+q*g*C)-A; x+=dw[j]*(n@(v*S*np.linalg.solve(M,v*S)))
    J=dw[1:]@((n@(D[:,None]*sin(th[:,1:])))-(n@D**2)/np.sqrt(om[1:]**2+1)); return x/v2,n@cos(th[:,0]),J,it
def tc(D,W,pts,J):
    r=np.sqrt(n); G=sum(g for g,_ in pts); C=np.diag((W*n).sum(1)+G)-W*r[:,None]*r; l,U=np.linalg.eigh(C); a=(U.T@(r*D))**2; D2=n@D**2
    f=lambda T:D2*np.log(4*pi*T)+J+a@digamma(.5+l/(2*pi*T)); T=brentq(f,1e-4,2,xtol=1e-13); z=l/(2*pi*T); al=D2-a@(z*polygamma(1,.5+z)); Bq=0.
    for k in range(400):
        o=pi*T*(2*k+1); tt=(U@((U.T@(r*D))/(o+l)))/r; d4=(W*(tt[:,None]-tt)**4); Bq+=2*pi*T*(-o*(n@tt**4)/24+n@(D*tt**3)/6-(n@d4@n)/48-sum(g*((n@tt**4)/24+(1-2*u)*(n@tt**2)**2/8) for g,u in pts))
    return T,3*al**2/(8*pi**2*Bq*T*T)
def full(D,W,pts): x,y,J,it=state(D,W,pts); T,j=tc(D,W,pts,J); return np.array([x,y,T,j])
if __name__=='__main__':
    K=181.25*11.6045; print('density of states per site and spin, unit 1/|t|: %.4f'%N0)
    for al in (0.,.12):
        D=gap(al); r=full(D,P*1e-9,[]); print('clean, gap cos 2f + %.2f cos 6f: x %.4f y %.4f gap/Tc %.3f jump %.3f'%(al,r[0],r[1],1/r[2],r[3]))
    D=gap(.12)
    print('NO FITTED NUMBER: 15% Cu on Tl, tabulated potentials in units of |t| = 181.25 meV x mass factor, 0.2 K unitary')
    for sc in (.78,1.):
        for sg in (0,1,-1):
            W0=Wabs(sg)*K*sc; print('mass factor %.2f, hopping changes x (%+d):'%(sc,sg),end=' ')
            for Tc in (25.,20.,15.):
                g=lambda L:(lambda r:r[2]*np.exp(L)-Tc)(full(D,W0/np.exp(L),[(.2/np.exp(L),1.)])); L=brentq(g,np.log(Tc*1.8),np.log(Tc*4.5),xtol=1e-4); r=full(D,W0/np.exp(L),[(.2/np.exp(L),1.)]); print('| Tc %d K: x %.3f y %.3f jump %.3f'%(Tc,r[0],r[1],r[3]),end=' ')
            print(flush=True)
    XS=(.284,.32,.357); print('EXTRA POINT SCATTERERS next to the dopants')
    for sg in (0,1,-1):
        W=Wabs(sg); W=W/(n@W@n)
        for u in (0.,.5,1.):
            tab=[]
            for sh in (0.,.06,.15,.3,.6):
                r=[]
                for G in np.geomspace(.5,4.5,6)*(1-sh*(.55 if u<1 else .75)): r.append(full(D,W*G*(1-sh),[(G*sh,u)] if sh else []))
                r=np.array(r); r=r[np.argsort(r[:,0])]
                tab.append([(float(PI(r[:,0],r[:,1])(x)),float(PI(r[:,0],r[:,3])(x))) if r[0,0]<=x<=r[-1,0] else (np.nan,np.nan) for x in XS])
            tab=np.array(tab)
            for i,x in enumerate(XS):
                ys,js=tab[:,i,0],tab[:,i,1]; o=np.argsort(js); print('hopping x (%+d), extra sigma %.1f, x=%.3f: share of extra 0,.06,.15,.3,.6: y'%(sg,u,x),np.round(ys,3),'jump',np.round(js,3),'| y at jump .64, .59, .54:',[round(float(np.interp(q,js[o],ys[o],left=np.nan,right=np.nan)),3) for q in (.64,.59,.54)],flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
