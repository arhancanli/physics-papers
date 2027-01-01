# Fermi-line program (limit of a gap much smaller than the band width). T = 0, d-wave gap D = cos kx - cos ky, static scatterers in the Born
# approximation with the lattice potential V(k-k'), plus point scatterers of any phase shift. Newton for the angles theta_k, current response from the
# Hessian. x = superfluid weight / normal Drude weight, y = residual / normal heat coefficient.
import numpy as np, resource
c,s=np.cos,np.sin
def lsco(p,tp=-.12,tpp=.06):
    e=lambda a,b:-2*(c(a)+c(b))-4*tp*c(a)*c(b)-2*tpp*(c(2*a)+c(2*b)); k=(np.arange(1000)+.5)*np.pi/1000; E=np.sort(e(*np.meshgrid(k,k)).ravel())
    return e,E[int((1-p)/2*len(E))]
def tl2201():                                   # band of Plate et al. 2005 in meV, constants as printed in arXiv:1312.6459, appendix B; unit |t1|/4
    t1,t2,t3,t4,t5,mu=[z/181.25 for z in (-725,302,15.9,-80.5,3.4,243.8)]
    return (lambda a,b:mu+t1/2*(c(a)+c(b))+t2*c(a)*c(b)+t3/2*(c(2*a)+c(2*b))+t4/2*(c(2*a)*c(b)+c(a)*c(2*b))+t5*c(2*a)*c(2*b)),0.
def line(e,mu,N=240):                           # points, weights (density of states), velocity
    f=(np.arange(N)+.5)*2*np.pi/N; o=np.pi if e(np.pi,0.)<mu else 0.; h=1e-5; lo=np.full(N,1e-6); hi=np.pi/np.maximum(abs(c(f)),abs(s(f))); g=lambda r:e(o+r*c(f),o+r*s(f))-mu; q=np.sign(g(lo))
    for _ in range(60): m=(lo+hi)/2; k=g(m)*q>0; lo=np.where(k,m,lo); hi=np.where(k,hi,m)
    X,Y=o+lo*c(f),o+lo*s(f); n=lo/abs((g(lo+h)-g(lo-h))/2/h); v=(e(X+h,Y)-e(X-h,Y))/2/h; return X,Y,n/n.sum(),v,(c(X)-c(Y))/2
site=lambda a,b,d:(lambda x,y:a+2*b*(c(x)+c(y))+4*d*c(x)*c(y))
plaq=lambda a,b:(lambda x,y:4*a*c(x/2)*c(y/2)+4*b*(c(x/2)*c(1.5*y)+c(1.5*x)*c(y/2)))
T={'pvH+7%':dict(On=(-.38155,-.02540,-.01377),Of=(-.05918,-.01731),Sn=(.06944,.00773),Sf=(-.02224,-.00386,.00333)),
   'pvH':dict(On=(-.35868,-.01290,.01109),Of=(-.04578,-.00772),Sn=(.07080,.00699),Sf=(-.00912,-.00457,.00062))}   # arXiv:2206.01348, tables I and II, unit |t|
def lsco_dopants(key,nS,nO): k=T[key]; return [(nS,plaq(*k['Sn'])),(nS,site(*k['Sf'])),(nO,site(*k['On'])),(nO,plaq(*k['Of']))]
tl_dopants=[(1.,site(.15572,.07750,.06697)),(1.,plaq(.10050,.03729))]                                              # table III
point=[(1.,site(1.,0.,0.))]
x_,w_=np.polynomial.legendre.leggauss(36); x_=(x_+1)/2; w_=w_/2
class Line:
    def __init__(z,band,pots,six=None):         # six = None: gap cos kx - cos ky; else cos 2f + six cos 6f, f = angle about (pi,pi)
        X,Y,z.n,z.v,z.D=line(*band); f=np.arctan2(Y-np.pi,X-np.pi); z.D=z.D if six is None else c(2*f)+six*c(6*f); z.D=z.D/abs(z.D).max(); W=sum(a*V(X[:,None]-X,Y[:,None]-Y)**2 for a,V in pots); z.W=W/(z.n@W@z.n); z.v2=z.n@z.v**2
    def xy(z,G,mix=()):                         # G = mean Born rate / gap; mix = [(rate/gap, sin^2 of the phase shift), ...] point scatterers
        W=z.W*G; n=z.n; out=0.; sc=1+G+sum(a for a,_ in mix); th=np.arctan(z.D/(3*sc))
        def solve(o,th):
            for _ in range(60):
                S,C=s(th),c(th); g=n@C; q=sum(a/(1-u*(1-g*g)) for a,u in mix); dq=sum(a*2*u*g/(1-u*(1-g*g))**2 for a,u in mix)   # point part: effective rate q(g); odd average of sin vanishes
                d=th[:,None]-th; Cn=W*c(d)*n; r=o*S-z.D*C+(W*s(d))@n+q*g*S; M=np.diag(o*C+z.D*S+Cn.sum(1)+q*g*C)-Cn; J=M-np.outer(S,(q-dq*g)*S*n) if mix else M
                st=np.linalg.solve(J,r); th=th-st
                if abs(st).max()<1e-12: break
            return th,M
        for t,q in zip(x_[::-1],w_[::-1]):
            o=sc*t*t/(1-t); th,M=solve(o,th); u=z.v*s(th); out+=sc*q*(2*t-t*t)/(1-t)**2*(n@(u*np.linalg.solve(M,u)))
        th,_=solve(1e-9,th); return out/z.v2,float(n@c(th))
    def curve(z,Gs,mix=lambda G:()): A=np.array([z.xy(G,mix(G)) for G in Gs]); return A[np.argsort(A[:,0])]
at=lambda A,x:float(np.interp(x,A[:,0],A[:,1])) if A[0,0]<=x<=A[-1,0] else float('nan')
if __name__=='__main__':
    Gs=np.geomspace(.15,7,14); gs=np.geomspace(.02,1.6,14)
    for nm,band,pots,xs in (('LSCO p=.22',lsco(.22),{'Sr':lsco_dopants('pvH',.22,0),'Sr+6%O':lsco_dopants('pvH',.22*.69,.06)},(.39,.31)),('LSCO p=.24',lsco(.24),{'Sr':lsco_dopants('pvH+7%',.24,0),'Sr+6%O':lsco_dopants('pvH+7%',.24*.69,.06)},(.18,)),('Tl2201',tl2201(),{'Cu on Tl':tl_dopants},(.357,.32,.284))):
        pots['point, weak']=point
        for k,d in pots.items():
            A=Line(band,d).curve(Gs); print('%-11s %-12s y at x=%s: %s'%(nm,k,xs,[round(at(A,x),3) for x in xs]),flush=True)
        L=Line(band,point); A=np.array([L.xy(1e-9,[(g,1.)]) for g in gs]); A=A[np.argsort(A[:,0])]; print('%-11s %-12s y at x=%s: %s'%(nm,'point, unitary',xs,[round(at(A,x),3) for x in xs]),flush=True)
    print('peak MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**20))
