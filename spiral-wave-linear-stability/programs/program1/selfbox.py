"""Self-test of box.py: the Gram matrix, the projected rows and P' of one cell and of the disc against a direct evaluation: exp(-rho) (Lap+om d-lam+fu+fv K_lam) exp(rho) y on a grid, Laplacian by differences, potentials straight from sol.npz.
usage: selfbox.py POTS SOL"""
import sys, os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from box import *
from fem2 import fall
pot=Pot(sys.argv[1]); sol=np.load(sys.argv[2]); om=pot.om; rg=np.random.default_rng(5); sm=sol["m"]; skm=1/(1-1j*om*sm); NT=1024; th=2*np.pi*np.arange(NT)/NT
def uv(r):                                                # u, v on the circle of radius r, unsheared angle
    if r<1: c=np.array([sol["d"][i,:nj]@zern(mm,nj,np.array([r*r]))[0][:,0] if nj else 0. for i,(mm,nj) in enumerate(zip(sm,sol["nj"]))])
    else:
        sn=sol["nodes"]; k=min(np.searchsorted(sn,r,side="right")-1,len(sn)-2); e=(sn[k+1]-sn[k])/2; X=(r-sn[k])/e-1; B=tables(np.array([X]),sol["b"].shape[1])[0][0]; c=B@np.concatenate([sol["y"][k]*np.array([[1],[e]]),sol["b"][k],sol["y"][k+1]*np.array([[1],[e]])]); a0,a1=sol["ag"][k],sol["ag"][k+1]; ph=np.sum(np.diff(sn)[:k]/2*(sol["ag"][1:k+1]+sol["ag"][:k]))+e*(a0*(1+X)+(a1-a0)*(1+X)**2/4); c=c*np.exp(1j*sm*ph)
    E=np.exp(1j*np.outer(th,sm)); return (E@c).real,(E@(c*skm)).real
worst=0
for n,l0,eta,cc in ((3,-.07+.4j,.8,0),(3,-.07+.4j,.8,3),(11,.5-.3j,.8,20),(3,-.07+.4j,.8,-1),(11,.2,.8,-1)):
    co=Core(pot,n,8,eta,40.,44.); L=co.L; co.pot=pot; G,H,T1,Gz=co.cell(cc,l0) if cc>=0 else co.disc(l0); D=len(G); x=rg.normal(size=D)+1j*rg.normal(size=D); K=1/(1+l0-1j*om*co.j)
    if cc>=0:
        a,b=co.nodes[cc],co.nodes[cc+1]; et=(b-a)/2; x=x/np.repeat(np.r_[1,1,np.arange(1,9)**2.,1,1],L); X=x.reshape(12,L)*np.r_[1,et,np.ones(8),1,et][:,None]; yr=lambda r: (tables(np.array([(r-a)/et-1]),8)[0][0]@X)/np.sqrt(r)
        rho=lambda r: eta*((r-1)**2/2 if r<2 else r-1.5)
    else:
        if n: 
            iE=np.linalg.inv(co.E[:,[a*13+i for a in range(L) for i in range(2)]]); rest=[a*13+i for a in range(L) for i in range(2,13)]; d=np.zeros(D,complex); d[rest]=x[:len(rest)]; d[[a*13+i for a in range(L) for i in range(2)]]=iE@(x[len(rest):]-co.E[:,rest]@x[:len(rest)]); dd=d.reshape(L,13)
        yr=lambda r: np.array([dd[i]@zern(mm,13,np.array([r*r]))[0][:,0] for i,mm in enumerate(co.m)]); rho=lambda r: 0.; a,b=0.,1.; et=.5
    xg,wg=np.polynomial.legendre.leggauss(40 if cc>=0 else 90); rr=a+et*(1+xg); s0=0; s1=0; hh=0; e=2e-3 if cc>=0 else 1e-3
    for r,w in zip(rr,wg*et):
        f=lambda s: np.exp(rho(s))*yr(s); st=[f(r+k*e) for k in (-3,-2,-1,0,1,2,3)] if a+3*e<r<b-3*e else None
        if st is None:                                     # near the ends: the polynomial is continued, only y needs it
            st=[np.exp((eta*((s-1)**2/2 if b<=2 else s-1.5)) if cc>=0 else 0.)*yr(s) for s in (r+k*e for k in (-3,-2,-1,0,1,2,3))]
        y2=(2*st[0]-27*st[1]+270*st[2]-490*st[3]+270*st[4]-27*st[5]+2*st[6])/(180*e*e); y1=(-st[0]+9*st[1]-45*st[2]+45*st[4]-9*st[5]+st[6])/(60*e); y=st[3]; lin=y2+y1/r-co.m**2/r**2*y+(1j*om*co.j-l0)*y
        u,v=uv(r); _,p,q=fall(u,v); E=np.exp(1j*np.outer(th,co.j)); g=(E@lin+p*(E@y)+q*(E@(K*y)))*np.exp(-rho(r)); g1=(E@y+q*(E@(K**2*y)))*np.exp(-rho(r)); s0+=w*r*np.mean(abs(g)**2); s1+=w*r*np.mean(abs(g1)**2)
    f0,f1=(x.conj()@G@x).real,(x.conj()@T1@x).real; er=max(abs(f0/s0-1),abs(f1/s1-1)); worst=max(worst,er); print("n",n,"cell",cc,"|P E x|^2 %.10g direct %.10g ; |P'E x|^2 %.10g direct %.10g"%(f0,s0,f1,s1),"H within G:",np.linalg.eigvalsh(.5*((G-H.conj().T@H)+(G-H.conj().T@H).conj().T))[0]>-1e-9*np.abs(G).max())
print("RESULT selftest box: largest relative difference %.1e: %s"%(worst,"PASS" if worst<1e-4 else "FAIL"))
