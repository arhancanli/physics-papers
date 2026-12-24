# Test of the expansion at the onset in high precision (no rigour): true star minus star with a radiative centre at M*+d, d=1e-2 ... 1e-6; exponents and coefficients.
import sys,os,time; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))); from ball import *
N,PR=52,320; ctx.prec=PR; setup(); z=[arb(0)]*5; f=lambda x:float(x.mid()) ; T0=time.time()
u=[Q(x) for x in ('39.6416','16.59838','0.15679','0.61092')]; M=Q('1.31839636')
def J4(J): return arb_mat(4,4,[J[i,j].mid() for i in range(4) for j in range(4)])
def solve(u,M,core,J=None,Xc='4e-4'):
    for it in range(9):
        F,Jn,inf=shoot(u,M,Star(N,PR,2.7,.6,False,Xc=Xc),z,core=core,wantV=J is None or it==0); 
        if Jn is not None: J=J4(Jn); K5=[Jn[i,4].mid() for i in range(4)]
        d=J.solve(arb_mat(4,1,[a.mid() for a in F])); u=[(u[i]-d[i,0]).mid() for i in range(4)]; m=max(abs(f(d[i,0])) for i in range(4))
        if m<1e-24: break
    return u,J,K5,inf
for it in range(6):   # the star at the onset: five equations
    F,J,inf=shoot(u,M,Star(N,PR,2.7,.6,False),z,core=-1); g=g0fun(D(u[0],[arb(1),None,None,None]),D(u[1],[None,arb(1),None,None]))[0]
    d=arb_mat(5,5,[x.mid() for x in J.entries()]+[g.d[0].mid(),g.d[1].mid(),0,0,0]).solve(arb_mat(5,1,[a.mid() for a in F]+[g.v.mid()])); u=[(u[i]-d[i,0]).mid() for i in range(4)]; M=(M-d[4,0]).mid(); m=max(abs(f(d[i,0])) for i in range(5)); print('onset newton',it,'%.1e'%m,flush=True)
    if m<1e-24: break
Js=J4(J); du=Js.solve(arb_mat(4,1,[-J[i,4].mid() for i in range(4)])); c=-inf['gx']; b=(g.d[0]*du[0,0]+g.d[1]*du[1,0])
print('M*',M.str(25),'u*',[x.str(18) for x in u],'\nL',u[3].exp().str(16),'R',u[2].exp().str(16),'Tc',u[1].exp().str(16),'k',(M*du[3,0]).str(12)); print('b',f(b),'c',f(c),'b/c',f(b/c),'r_c/(M-M*)^.5',f((b/c).sqrt()))
P,T4,Pr,Pg,lr=gas(D(u[0],[arb(1),None,None,None]),D(u[1],[None,arb(1),None,None])); rho=ex(lr); e=eps(lr,D(u[1],[None,arb(1),None,None])); q=rho*e; ga=grads(u[0],u[1],P.v,Pr.v,Pg.v,kappa(lr.v,u[1]),arb(1))[1]
dp=K.Cp*(rho.v*K.Cm/3)*rho.v/P.v; K0=ga*dp*c; print('CNO/pp ... grad_ad',f(ga),"|(lnP)'(0)|",f(dp),'predicted coefficient of (M-M*)^2 in lnTc',f(-K0*(b/c)**2/2),'jump of the second Taylor coefficient x2',f(-K0*(b/c)**2))
B=arb(16)/105; km=B*K0/2*K.Cm/2*(-rho.d[1]); kl=-B*K0/2*K.Cm*K.Ce/2*q.d[1]; print('kick at the centre: mass %.6g x_c^3.5 (>0), luminosity %.6g x_c^3.5 (<0)'%(f(km),f(kl)))
# response to a point mass and a point source at the centre: linear equation, solution x^(-3/2)(x a(x), b(x)), started from its leading terms at x1
prev=None
for i in range(2,13):
    d=Q('1e-2')*(arb(1)/arb(10)**(arb(i-2)/2)); d=d.mid(); M1=(M+d).mid(); u0=[(u[j]+du[j,0]*d).mid() for j in range(4)]; Xc='1e-3' if i<4 else '4e-4'
    ur,Jr,_,_=solve(u0,M1,-1,Js); ut,Jt,_,it=solve(ur,M1,1,Js,Xc); D_=[f(ut[j]-ur[j]) for j in range(4)]; xc=f(it['xc']); dd=f(d)
    s='d=%.3e x_c/d %.7f lnTc/d^2 %.6f lnPc/d^3 %.5f lnR/d^3.5 %.6f lnL/d^3.5 %.6f'%(dd,xc/dd,D_[1]/dd**2,D_[0]/dd**3,D_[2]/dd**3.5,D_[3]/dd**3.5)
    if prev: from math import log; s+=' | exponents x_c %.4f lnTc %.4f lnPc %.4f lnR %.4f lnL %.4f'%tuple(log(p/q)/log(prev[5]/dd) for p,q in zip((prev[4],prev[1],prev[0],prev[2],prev[3]),(xc,D_[1],D_[0],D_[2],D_[3])))
    print(s,'%.0fs'%(time.time()-T0),flush=True); prev=D_+[xc,dd]
print('RESULT onset_exp done')
