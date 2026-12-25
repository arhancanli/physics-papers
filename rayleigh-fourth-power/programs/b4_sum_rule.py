# b4: two electrons in 1D (soft Coulomb), sinc grid: Thomson cancellation in velocity gauge, polarisability; hydrogen frequency-dependent polarisability; ratio blue/red
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); OUT = sys.argv[1]
from guard import guard, rss; guard()
import numpy as np, scipy.sparse as sp, scipy.sparse.linalg as sl
h=0.5; n=60; x=h*(np.arange(n)-(n-1)/2); i=np.arange(n)
d=i[:,None]-i[None]; s=np.where(d%2==0,1.0,-1.0)
with np.errstate(divide='ignore',invalid='ignore'):
    T=np.where(d==0,np.pi**2/3,2*s/d**2)/h**2          # -d^2/dx^2
    P=np.where(d==0,0,s/d)/h                           # d/dx ; p=-i d/dx
V=-2/np.sqrt(x*x+0.5)                                  # charge 2
I=np.eye(n); W=1/np.sqrt((x[:,None]-x[None])**2+0.7)
def H(v): v=v.reshape(n,n); return (T@v+v@T+(V[:,None]+V[None]+W)*v).ravel()
A=sl.LinearOperator((n*n,n*n),matvec=H,dtype=float)
E,U=sl.eigsh(A,k=6,which='SA',tol=1e-13,ncv=60); o=np.argsort(E);E=E[o];U=U[:,o]
sy=[round(float(np.sum(U[:,j].reshape(n,n)*U[:,j].reshape(n,n).T)),3) for j in range(6)]
p=U[:,0]; f=p.reshape(n,n); X=(x[:,None]+x[None]); D=(X*f).ravel(); D-=p*(p@D)
Pf=(P@f+f@P.T).ravel()                                 # sum d/dx_j phi ; 2p phi = -2i Pf
def res(z,b):
    B=sl.LinearOperator((n*n,n*n),matvec=lambda v:H(v)-(E[0]+z)*v+(p@v)*p*3,dtype=float)
    y,info=sl.minres(B,b,rtol=1e-13,maxiter=20000); return y
M=lambda w: D@res(w,D)+D@res(-w,D)
print('C1: E0..E3 =',np.round(E[:4],5),' exchange symmetry',sy[:4])
print('C2: velocity gauge: contact 2N=4, sum of the two second-order terms, difference, w^2 M(w)')
ws=[0.02,0.0356,0.0632,0.112,0.2]; am=[]; M0=M(0.0); csv=open(os.path.join(OUT,'two_electrons.csv'),'w'); csv.write('w,second_order_minus_contact,M(0)\n')
for w in ws:
    S=4*(Pf@res(w,Pf)+Pf@res(-w,Pf)); m=M(w); am.append(S-4)
    csv.write('%.6e,%.10e,%.8f\n'%(w,S-4,M0))
    print('  w=%.4f  sum %.9f  sum-4 %.6e  w^2 M %.6e  ratio %.5f'%(w,S,S-4,w*w*m,(S-4)/(w*w*m)))
csv.close(); print('  slope of ln amplitude^2 (length: w^2M) over the decade .02-.2: %.4f ; M(0)=%.5f'%(np.polyfit(np.log(ws),np.log([(w*w*M(w))**2 for w in ws]),1)[0],M(0.0)))
# hydrogen dynamic polarisability, Laguerre basis r^(j+1) e^{-r}, l=1, atomic units
from math import factorial as F
nb=14
def pol(w):
    S=np.array([[F(a+b+4)/2.0**(a+b+5) for b in range(nb)] for a in range(nb)])     # u_a=r^{a+2}e^{-r}
    def I_(q): return F(q)/2.0**(q+1)
    K=np.zeros((nb,nb)); 
    for a in range(nb):
        for b in range(nb):
            pa,pb=a+2,b+2
            # int u_a' u_b' /2 + l(l+1)/2r^2 - 1/r
            K[a,b]=0.5*(pa*pb*I_(pa+pb-2)-(pa+pb)*I_(pa+pb-1)+I_(pa+pb))+I_(pa+pb-2)-I_(pa+pb-1)
    b=np.array([2*I_(a+2+2) for a in range(nb)])/np.sqrt(3)
    sc=1/np.sqrt(np.diag(S)); K=K*sc[:,None]*sc; S=S*sc[:,None]*sc; b=b*sc
    return sum(b@np.linalg.solve(K+(0.5+z)*S,b) for z in (w,-w))
eV=27.211386; lam=lambda nm:1239.84198/nm/eV
print('C3: hydrogen static polarisability %.6f a0^3 (4.5)'%pol(0.0))
a4,a7=pol(lam(450)),pol(lam(700)); print('  pol(450nm)=%.4f pol(700nm)=%.4f ; (700/450)^4=%.4f ; hydrogen ratio %.4f ; bounds of the paper [%.3f, %.3f]'%(a4,a7,(700/450)**4,(700/450)**4*(a4/a7)**2,(700/450)**4*(1-(lam(700)/.375)**2)**2,(700/450)**4/(1-(lam(450)/.375)**2)**2))
# air: Edlen-type dispersion (Peck & Reeder 1972, standard air) and depolarisation factor (Bates 1984 fit) - check of size only
nr=lambda um:1e-8*(8060.51+2480990/(132.274-um**-2)+17455.7/(39.32957-um**-2))
kf=lambda um:(78.084*(1.034+3.17e-4/um**2)+20.946*(1.096+1.385e-3/um**2+1.448e-4/um**4)+0.934)/(78.084+20.946+0.934)
print('  air: (n-1) 450/700: %.4e %.4e ; ratio with dispersion and King factor %.3f'%(nr(.45),nr(.7),(700/450)**4*(nr(.45)/nr(.7))**2*kf(.45)/kf(.7)))
for nm,vib in ((450,2329.9),(450,1556.4),(532,2329.9),(532,1556.4)): print('  Raman from %d nm, shift %.1f cm^-1 (N2 or O2 vibration): %.1f nm'%(nm,vib,1e7/(1e7/nm-vib)))
print('rss %.0f MB'%rss())
