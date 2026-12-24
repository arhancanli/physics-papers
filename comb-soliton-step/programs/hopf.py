# Program 1c. usage: hopf.py ETA  : locates zH in floating point, then certifies on |z-z*|<=ETA: exactly one critical pair, d Re(lambda)/dz < 0, enclosure of omega.
# lambda'(z)=tr(Pi M'), Pi = projector for the disc |zeta-M_jj|=g, |Pi-e_j e_j^T|<=theta/(1-theta), |tr(rank<=2 op)|<=2*norm. M' : Cauchy estimate on the disc |delta|<=H for the unknown part.
import sys, os, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import step as S
from sweep import guess
def crit(z,u):
    u,L=S.newton(u,z); e=np.linalg.eigvals(L); e=e[e.imag>1]; return e[np.argmax(e.real)],u
def main():
    eta=float(sys.argv[1]); a,b=[float(x) for x in os.environ.get('HB','4.75,4.8125').split(',')]; u=guess(a); fa,_=crit(a,u); fb,_=crit(b,u)
    for i in range(30):
        c=a+(b-a)*fa.real/(fa.real-fb.real); fc,u=crit(c,u)
        if abs(fc.real)<1e-13: break
        if fc.real>0: a,fa=c,fc
        else: b,fb=c,fc
    zs=round(c*2**40)/2**40; print('floating zH = %.12f omega = %.12f'%(c,fc.imag))
    if eta==0: return
    H=2**-9; o=S.patch(zs,u,[H],keep=True); assert o is not None,'patch failed'
    s=o['sect'][0]; cen=s['ev']; J=np.where(cen.real>-.5)[0]; assert len(J)==2; qn=o['qn']; r=o['r']; rho=o['rho']; e=eta
    hi=sum(qn[m]*e**m for m in range(2,5))+o['qe'][0]+e*o['qe'][1]; pert=S.up(s['nR']*(hi+rho)/(1-s['eI'])); A=s['A0']+e*s['A1']; dg=np.diag(A).copy(); off=S.up(A.sum(0)-dg+s['e0d']+e*s['e1d']+s['tl']+2*s['eI']*A.sum(0)+2*pert+e*qn[1])
    dab=e*abs(s['d1']); g=0.4; N=S.N; d1p=S.up(sum(m*qn[m]*e**(m-1) for m in range(2,5))+rho/(H-e)+o['qe'][1])   # norm of L'(true)-L1
    A1=s['A1']; nM1=S.up(max(float(A1.sum(0).max())+qn[1], o['aRC1']+qn[1]+1)*(1+2*s['eI'])+s['nR']*d1p/(1-s['eI'])); res=[]
    for j in J:
        # right eigenvector x=e_j+xi (l1), left y=e_j+et (dual norm), other columns: rest block (D-z)(...) with theta<1; |z-M_jj|<=g0:=off_j
        g0=off[j]; dist=abs(cen-cen[j])-dab-dab[j]-g0; dist[j]=np.inf; assert dist.min()>.3
        dT=S.d*(N+1)**2+zs-.2-abs(cen[j])-g0-dab[j]; tcol=S.up(s['aRC'].sum(0).max()+s['nR']*e*qn[1]+2*pert+qn[0]+e*qn[1])
        th=max(float((off/dist).max()),tcol/dT); assert th<1
        xi=S.up(off[j]/dist.min()/(1-th)); row=A[j].copy(); row[j]=0
        et=S.up(max(float(((row+2*pert+s['e0d'][j]+2*s['eI']*A.max())/dist).max()),float((s['aRC'][j].max()+s['nR']*e*qn[1]+2*pert)/dT))/(1-th))
        dP=s['nR']*d1p/(1-s['eI'])+2*s['eI']*nM1; col=S.up(A1[:,j].sum()+qn[1]*0+2*(s['tlp'][j])+dP); rwm=S.up(max(float(A1[j].max()),s['aRC1r'][j])+dP); m=abs(s['d1'][j])+dP
        er=S.up((rwm*xi+et*col+et*nM1*xi+m*et*xi)/(1-et*xi)+dP+s['e1d'][j]); res.append((s['d1'][j],er,th))
        print('  pair member',cen[j],'M1_jj',s['d1'][j],'error',er,'theta',th,'xi',xi,'eta',et,'nM1',nM1,'pert',pert)
    ok=all(x.real+er<0 for x,er,_ in res) and o['even']['c']>=.4
    # discs at |delta|<=eta, W=1: |lambda-M_jj| <= off_j
    j=[k for k in J if cen[k].imag>0][0]; rad=off[j]+dab[j]
    np.savez_compressed('data/hopf_neck.npz',z0=[zs],h=[H],eta=eta,r=[r],R=[o['R']],U=np.array([o['U']]),d1=[max(x.real+er for x,er,_ in res),min(x.real-er for x,er,_ in res)],om=[cen[j].imag,rad])
    print('RESULT hopf N',N,'eta',eta,'r %.1e'%r,'dRe/dz in [%.4f,%.4f]'%(min(x.real-er for x,er,_ in res),max(x.real+er for x,er,_ in res)),'omega in %.6f +- %.1e'%(cen[j].imag,rad),'zH in (%.10f,%.10f) if signs differ at the ends'%(zs-eta,zs+eta),'z*',repr(zs),'others Re < -',o['even']['c'],'PASS' if ok else 'FAIL')
main()
