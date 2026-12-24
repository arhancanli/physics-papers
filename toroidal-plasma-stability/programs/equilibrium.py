# Equilibrium module for the floating-point tests. psi=w2(r)Z^2+U(r), r=R^2. Shares no code with cert1.py and cert2.py, only the numbers in exA/exB/exC.json.
import os, sys; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import json, numpy as np
class Eq:
    def __init__(s,name,F2=None,k=None):
        f=lambda t:float(int(str(t).split('/')[0]))/float(int((str(t).split('/')+['1'])[1]))
        e=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'ex%s.json'%name))); s.name=name
        s.al,s.k2,s.d,s.pb,s.ZB,s.F2min=[f(e[k]) for k in('al','k2','d','psib','ZB','F2min')]; s.rl,s.rh=f(e['rl']),f(e['rh'])
        s.mono=[(i,k,f(c)) for i,k,c in e['m1']]; s.P=2*(s.al+s.k2); s.A=2*(1-s.al)+4*s.d; s.F2=F2 or s.F2min; s.F0=np.sqrt(s.F2)
        s.axis_coef=s.k2/4+s.d/2; s.q0=s.F0/np.sqrt(4*2*s.axis_coef*1.0)/1.0   # q0=F0/(R sqrt(psi_RR psi_ZZ)); psi_RR=4U''=8 axis_coef, psi_ZZ=2 w2=2
        s.q0=s.F0/np.sqrt(8*s.axis_coef*2)
    def L(s,x): return np.where(abs(x)<1e-3,1-x/2+x*x/3-x**3/4+x**4/5,np.log(1+x)/np.where(x==0,1,x))
    def Uh(s,x):   # U/x^2
        ser=sum((-1)**k*x**(k-2)/(k*(k-1)) for k in range(2,12)); full=((1+x)*np.log(1+x)-x)/np.where(x==0,1,x)**2
        return s.k2/4+s.d*np.where(abs(x)<2e-2,ser,full)
    def Y(s,x): return s.k2/2+s.d*s.L(x)
    def w2(s,r): return s.al*r+1-s.al
    def psi(s,R,Z): x=R*R-1; return s.w2(R*R)*Z*Z+x*x*s.Uh(x)
    def dpsi(s,R,Z): x=R*R-1; return 2*R*(s.al*Z*Z+x*s.Y(x)),2*s.w2(R*R)*Z
    def F(s,psi): return np.sqrt(s.F2-2*s.A*psi)
    def Fp(s,psi): return -s.A/s.F(psi)
    def r_of_sigma(s,sg):   # solve sign(x) sqrt(U)=sg
        x=sg/np.sqrt(s.axis_coef)
        for _ in range(60):
            x=np.clip(x,-0.95,3.0); g=x*np.sqrt(s.Uh(x))-sg; dg=s.Y(x)/(2*np.sqrt(s.Uh(x))); x=x-g/dg
        assert abs(x*np.sqrt(s.Uh(x))-sg).max()<1e-12
        return 1+x,2*np.sqrt(s.Uh(x))/s.Y(x)      # r, dr/dsigma
    def surf(s,sr,t):   # point on psi=pb sr^2 ; returns R,Z and derivatives wrt sr and t
        a=np.sqrt(s.pb); c,S=np.cos(t),np.sin(t); r,dr=s.r_of_sigma(a*sr*c); w=s.w2(r); R=np.sqrt(r); Z=-a*sr*S/np.sqrt(w)
        rs,rt=dr*a*c,-dr*a*sr*S; Rs,Rt=rs/(2*R),rt/(2*R); dZr=-Z*s.al/(2*w)
        return R,Z,Rs,Rt,-a*S/np.sqrt(w)+dZr*rs,-a*sr*c/np.sqrt(w)+dZr*rt
    def B(s,R,Z): pR,pZ=s.dpsi(R,Z); return pZ/R,s.F(s.psi(R,Z))/R,-pR/R     # (R,phi,Z)
