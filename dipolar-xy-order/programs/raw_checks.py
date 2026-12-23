# Compares the one-sided bounds of programs A and B with values at random points, in floating point.  The values come from
# rawlib.py, which shares no code with the programs.  Illustration and protection against slips; no part of the proof.
import sys,os
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np
from math import pi,log,sqrt
from rawlib import *
import cert_a as A, cert_b as B
rng=np.random.default_rng(int(sys.argv[1]) if len(sys.argv)>1 else 11); ok=True
def say(name,v,bound=0.):
    global ok; g=v<=bound; ok&=bool(g); print(('ok    ' if g else 'WRONG ')+name+': %.3e'%v,flush=True)
sq3={'sq':(0,Raw2),'tri':(1,Raw2),'fcc':('fcc',Raw3),'bcc':('bcc',Raw3)}
for nm in ('sq','tri','fcc','bcc'):
    arg,R=sq3[nm]; ths,th,s,mk=A.CASES[nm]; La=mk(); Lb=B.CASE[nm][2](); S=R(arg); TA=A.law(th*A.UP,La.P); TB=B.Temp(*B.CASE[nm][0],Lb.P)
    if nm in ('sq','tri'):
        say(nm+' z: program A, B against this evaluation',max(abs(float(La.zT.mid)-S.z),abs(float(Lb.zT.mid())-S.z)),1e-7); j=rng.integers(0,len(La.w),20000); d=rng.uniform(-1,1,(2,20000))*La.e[j]
        say(nm+' A: largest (omega bound - omega) at 20000 random points of cells',float((La.om[j]-(1-that(arg,La.u[0][j]+d[0],La.u[1][j]+d[1])/S.z)).max()))
        i=rng.integers(0,200,20000); k=rng.integers(0,400,20000); a=(np.arange(201)/200)**2/2; full=np.concatenate([-a[:0:-1],a]); u=a[i]+(a[i+1]-a[i])*rng.random(20000); v=full[k]+(full[k+1]-full[k])*rng.random(20000); mid=(i<3)&(k>=197)&(k<203)
        I1,I2=np.meshgrid(np.arange(200),np.arange(400),indexing='ij'); M=(I1<3)&(I2>=197)&(I2<203); num=np.full(M.shape,-1); num[~M]=np.arange((~M).sum()); c=num[i,k]; g=~mid; om=1-that(arg,u,v)/S.z
        say(nm+' B: the same',float((Lb.om[c[g]]-om[g]).max())); nq=rng.uniform(-.5,.5,(2,20000))*rng.random(20000)**2; Qn=lambda x,y:np.sqrt((x*x-arg*x*y+y*y)/sqrt(1-arg*arg/4.)); vq=Qn(*nq)
        T=lambda x,y:that(arg,x,y); lam=lambda x,y:(T(x,y)-.5*(T(x+nq[0],y+nq[1])+T(x-nq[0],y-nq[1])))/S.z; ia=np.searchsorted(La.rho,vq); x,y=La.u[0][j]+d[0],La.u[1][j]+d[1]; m=ia<len(La.rho); say(nm+' A: largest (lam_q(k) - bound) for 20000 random q, k',float((lam(x,y)-La.LA[np.minimum(ia,len(La.rho)-1),j])[m].max()))
        ib=np.searchsorted(Lb.ro,vq); m=g&(ib<len(Lb.ro)); say(nm+' B: the same',float((lam(u,v)-Lb.L[np.minimum(ib,len(Lb.ro)-1),c])[m].max()))
        r=rng.random(4000)*float(La.u0.mid)*.999; f=rng.random(4000)*2*pi; ar=sqrt(1-arg*arg/4.); e2=np.sin(f)/sqrt(1-arg*arg/4.)*r*sqrt(ar); e1=np.cos(f)*r*sqrt(ar)+arg/2*e2
        say(nm+' A: central disc, largest (k0|u| - omega)',float((La.k0*r-(1-that(arg,e1,e2)/S.z)).max()))
    else:
        V=np.array(A.Space.V[nm]); N=48; pts=[]      # cells of program A rebuilt from their numbering
        cen=[];hw=[]
        for l in range(6):
            n=np.meshgrid(np.arange(1,N,2),np.arange(1-N,N,2),np.arange(1-N,N,2),indexing='ij'); m=np.max([abs(x) for x in n],0)>N//2; cen.append(np.array([x[m] for x in n])*pi/(N*2.**l)); hw.append(np.full(m.sum(),pi/(N*2.**l)))
        cen=np.concatenate(cen,1); hw=np.concatenate(hw); j=rng.integers(0,len(hw),6000); F=lambda o,c,e:np.maximum(e-o,0)*(.5*np.maximum(np.sqrt(4*((.8+c)/o+.25))-.5,0)+.01/o); d=rng.uniform(-1,1,(3,512,6000))*hw[j]; c=np.cos(np.einsum('vk,kpn->vpn',V.astype(float),cen[:,j][:,None,:]+d)); om=1-c.mean(0)
        say(nm+' A: largest (omega bound - omega) at 512 random points of 6000 cells',float((La.om[0][j]-om).max())); say(nm+' A: largest (|cos| mean - bound)',float((abs(c).mean(0)-La.ca[j]).max()))
        for e in (.3,1.): x=F(om,La.ca[j],e); say(nm+' A: largest (mean over the cell - three standard errors - two-point bound), eta=%.1f'%e,float((x.mean(0)-3*x.std(0)/sqrt(512)-.5*(F(La.om[0][j],La.ca[j],e)+F(La.om[1][j],La.ca[j],e))).max()),1e-9)
    gap=[]; cold=[]
    for n in range(14):
        r1=float(A.lo(La.r0))*(.5/float(A.lo(La.r0)))**rng.random(); r2=min(.5,r1*(1+.04*rng.random())); w1=rng.random()*1.02; w2=w1+.03*rng.random(); e=list(np.geomspace(.01,.25,16))+[.3+.06*k for k in range(17)]
        ma=A.box(La,r1,r2,w1,w2,s,TA,e,goal=9.); mb=B.prove(Lb,(r1,r2,w1,w2),B.CASE[nm][1],TB,e,enough=9.)
        for q in range(3):
            r=rng.uniform(r1,r2); T=float(TA(A.iv.mpf(r)).mid); y=min(1.,rng.uniform(w1,w2)-T/S.z*H(r)/r**2); m=raw(S,r,y,T,s); gap+=[m-ma,m-mb]; T1=T*rng.random()
            if y>=-T1/S.z*H(r)/r**2: cold.append(raw(S,r,y,T1,s)-m)
    say(nm+' A, B: largest (box margin - margin at a random point), 14 boxes',-min(gap)); say(nm+' largest decrease of the margin when T is lowered at fixed (r,y), %d pairs'%len(cold),-min(cold),1e-12); La=Lb=S=None
print('RESULT raw_checks '+('OK' if ok else 'FAIL')); sys.exit(0 if ok else 1)
