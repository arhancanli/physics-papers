"""Self-test of core2.py: |P E x|^2, |P'E x|^2, |E x|^2 of single cells and of the disc against the operator applied by differences in r to the complete function exp(rho) y in the plane. usage: selfcore2.py SOL"""
import sys, os; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from core2 import *
bg=Background(sys.argv[1]); om=bg.om; co=Core2(bg,8,LP=54); rg=np.random.default_rng(3); worst=0; NT=512; th=2*np.pi*np.arange(NT)/NT
def fields(r):
    u,ps=bg.coef(r); E=np.exp(1j*np.outer(th,bg.m))*np.exp(1j*bg.m*ps); U=(E@u).real; V=(E@(u/(1-1j*om*bg.m))).real; W=U-(V+BB)/AA; return ((1-2*U)*W+U*(1-U))/EPS,-U*(1-U)/(AA*EPS)
rho=lambda r: 0. if r<=1 else ETA*((r-1)**2/2 if r<2 else r-1.5)
for n,l0,c in ((3,-.07+.4j,0),(3,-.07+.4j,2),(11,.5-.3j,7),(40,.1,33),(3,-.07+.4j,-1),(11,.2+0j,-1)):
    co.setn(n); G,H,T1,Gz=co.cell(c,l0) if c>=0 else co.disc(l0); D=len(G); x=rg.normal(size=D)+1j*rg.normal(size=D); K=1/(1+l0-1j*om*co.j); e=1e-3
    if c>=0:
        a,b=co.cells[c]; h=(b-a)/2; nf=co.nb+4; x=x/np.repeat(np.r_[1,1,1+np.arange(co.nb)**2.,1,1],co.L); Xc=x.reshape(nf,co.L); y=lambda r: (np.r_[herm(np.array([(r-a)/h-1]),h)[0][0][:2],bub(np.array([(r-a)/h-1]),co.nb)[0][0]*h*h,herm(np.array([(r-a)/h-1]),h)[0][0][2:]]@Xc)*np.exp(1j*co.j*bg.phi(r))/np.sqrt(r); r_,w_=co.C[c][0],co.C[c][1]
    else: Xc=x.reshape(co.L,co.nj); Xc=Xc/(1+np.arange(co.nj))**2; x=Xc.ravel(); a,b=0.,1.; y=lambda r: np.array([sum(Xc[i,q]*zer(m,q,np.array([r]))[0][0] for q in range(co.nj)) for i,m in enumerate(co.mm)]); r_,w_=co.rd,co.wd/co.rd
    s=np.zeros(3)
    for r,w in zip(r_,w_):
        g=[np.exp(rho(r+q*e))*y(r+q*e) for q in range(-3,4)]; d2=(2*g[0]-27*g[1]+270*g[2]-490*g[3]+270*g[4]-27*g[5]+2*g[6])/(180*e*e); d1=(-g[0]+9*g[1]-45*g[2]+45*g[4]-9*g[5]+g[6])/(60*e); z=g[3]; lin=d2+d1/r-co.mm**2/r**2*z+(1j*om*co.j-l0)*z; p,q=fields(r); E=np.exp(1j*np.outer(th,co.j)); v=(E@lin+p*(E@z)+q*(E@(K*z)))*np.exp(-rho(r)); v1=(E@z+q*(E@(K*K*z)))*np.exp(-rho(r)); s+=w*r*np.array([np.mean(abs(v)**2),np.mean(abs(v1)**2),(abs(z*np.exp(-rho(r)))**2).sum()])
    f=[(x.conj()@A@x).real for A in (G,T1,Gz)]; er=max(abs(u/v-1) for u,v in zip(f,s)); worst=max(worst,er); print("n",n,"cell",c,"matrices",np.array(f),"direct",s,"least eigenvalue of G-H*H / size %.1e"%(np.linalg.eigvalsh(G-H.conj().T@H)[0]/np.abs(G).max()))
print("RESULT selfcore2: largest relative difference %.1e: %s"%(worst,"PASS" if worst<1e-4 else "FAIL"))
