"""Potentials f_u, f_v of the approximate spiral as polynomials of degree <=18 in r on every cell (values at 30 Gauss points, Fourier modes |l|<=LP), with a bound of the error; the disc r<1 exactly.
The enclosure (function model) is the one of the accepted core certificate.  usage: pots.py SER.npz SOL.npz OUT.npz R2 LP"""
import sys, os, numpy as np
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fem2 import *
ser,sol=np.load(sys.argv[1]),np.load(sys.argv[2]); R2,LP=float(sys.argv[4]),int(sys.argv[5]); om=float(ser["omega"]); nodes=np.r_[1,1.25,1.5,1.75,np.arange(2,R2+.25,.5)]; nc=len(nodes)-1; etas=np.diff(nodes)/2; dp,ng,NTH=18,30,1024
sn,sag,sm=sol["nodes"],sol["ag"],sol["m"]; RS=sn[-1]; assert R2<=RS; skm=1/(1-1j*om*sm); sb=sol["b"].shape[1]; ag=np.interp(nodes,sn,sag); phi=np.r_[0,np.cumsum(etas*(ag[1:]+ag[:-1]))]
x,w=np.polynomial.legendre.leggauss(ng); PF=test(x,30); sup=np.sqrt((2*np.arange(30)+1)/2); nl=14; xc=np.cos(np.pi*(np.arange(dp+1)+.5)/(dp+1)); PC=test(xc,nl+1); RHO=np.array([2.5,3,4,5,6,8,10,14.])
bw=(-1.)**np.arange(dp+1)*np.sin(np.pi*(np.arange(dp+1)+.5)/(dp+1)); LI=bw/(x[:,None]-xc); LI=LI/LI.sum(1)[:,None]
def model(F,al,j):
    c=(PF*w)@F; e_hi=sup[nl+1:]@np.abs(c[nl+1:]); a0,a1=ag[j],ag[j+1]; f=lambda t: phi[j]+etas[j]*(a0*(1+t)+(a1-a0)*(1+t)**2/4); v=(PC.T@c[:nl+1])*np.exp(1j*f(xc)[:,None]*al); amax=max(a0,a1); lb=np.abs(al)
    im=lambda r: etas[j]*(amax*(r-1/r)/2+abs(a1-a0)/4*(r*r-1/r**2)/2); S=np.array([(sup[:nl+1]*r**np.arange(nl+1.))@np.abs(c[:nl+1])*np.exp(np.minimum(lb*im(r),600))*4*r**-dp/(r-1) for r in RHO]).min(0); return LI@v,float((e_hi+S).sum())+1e-13*len(al)*21
def th(c,ms): k=np.zeros((len(c),NTH),complex); k[:,ms%NTH]=c; return np.fft.ifft(k,axis=1).real*NTH
pv,qv,er=[],[],[]; lm=2*sm[-1]; al=np.arange(-lm,lm+1); far=np.abs(al)>LP
for j in range(nc):
    r=nodes[j]+etas[j]*(1+x); k=np.searchsorted(sn,nodes[j]+1e-9)-1; e=(sn[k+1]-sn[k])/2; X=(r-sn[k])/e-1; B0=tables(X,sb)[0]
    z=B0@np.concatenate([sol["y"][k]*np.array([[1],[e]]),sol["b"][k],sol["y"][k+1]*np.array([[1],[e]])]); _,p,q=fall(th(z,sm),th(z*skm,sm)); ph,qh=[(np.fft.fft(f,axis=1)/NTH)[:,al%NTH] for f in (p,q)]
    a,ea=model(ph[:,~far],al[~far],j); b,eb=model(qh[:,~far],al[~far],j); ea+=(np.abs((PF*w)@ph[:,far])*sup[:,None]).sum(); eb+=(np.abs((PF*w)@qh[:,far])*sup[:,None]).sum(); pv.append(a); qv.append(b); er.append((ea,eb))
nsd=120; ss,ws=np.polynomial.legendre.leggauss(nsd); ss=(ss+1)/2; ws=ws/4; z=np.zeros((nsd,len(sm)),complex); nj=sol["nj"]; g=np.zeros((nsd,len(sm)),complex)
for i,mm in enumerate(sm):
    if nj[i]: Z=zern(mm,nj[i],ss)[0]; z[:,i]=sol["d"][i,:nj[i]]@Z; g[:,i]=sol["g0"][i,:nj[i]]@Z
_,p,q=fall(th(z,sm),th(z*skm,sm)); ix=np.arange(-88,89)%NTH; er=np.array(er)
np.savez(sys.argv[3],om=om,nodes=nodes,LP=LP,p=np.array(pv),q=np.array(qv),er=er,ss=ss,ws=ws,pd=(np.fft.fft(p,axis=1)/NTH)[:,ix],qd=(np.fft.fft(q,axis=1)/NTH)[:,ix],phi=phi,ag=ag)
print("cells",nc,"R2",R2,"LP",LP,"largest potential errors",er.max(0),"at r=",nodes[er.argmax(0)])
