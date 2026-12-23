# Data of the figure (floating point, not certified): d=3, S=1/2, T=0.  For each density the best constant c in n_0 >= c rho(1-rho) that the two methods give at this single
# density, and the value of linear spin-wave theory.  usage: figure_data.py
import math, os, sys
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import numpy as np, cert_a_all as A, cert_b as B
YS=(0.,.02,.05,.1,.2,.4,.7,1.)
def direct(f):                                            # uniform twist: min over y of the best value over (eta,lambda,nu)
    rg=np.random.default_rng(1); out=9.
    for y in YS:
        b=(f,f,y,y,False); w=np.array([min(1.,.62*2/3/f**(2/3)),.12,min(1.,max(.1,math.sqrt(max(y,.02))))]); v=-9.; best=-9.
        for sc in (True,False):
            u=w.copy(); u[0]=min(.9,u[0]) if sc else .8; v=A.quick('d3-half',b,(sc,)+tuple(u),30); step=.35
            for _ in range(160):
                n=u*np.exp(rg.normal(size=3)*step*(rg.random(3)<.6)); n[2]=min(1.,n[2]); n[0]=n[0] if sc else min(1.,n[0]); x=A.quick('d3-half',b,(sc,)+tuple(n),30)
                if x>v: v,u=x,n
                else: step=max(.96*step,.02)
            best=max(best,v)
        out=min(out,best)
    return out
def cond(F,f):                                            # twist with the condensate: largest s<=1/2 for which L>R is possible for all y
    good=[s for s in np.arange(.02,.505,.02) if min(F.best(.5,s,0.,f,f,y,y,False)[0] for y in YS)>0]; return max(good) if good else 0.
def waves(f,n=96):
    c=np.cos((np.arange(n)+.5)*np.pi/n); g=(c[:,None,None]+c[None,:,None]+c[None,None,:])/3; m=.5*(1-f); R=np.sqrt((1-4*m*m*g)/(1-g)); D=(R+1/R).mean()/4-.5; return ((.5-D)**2-m*m)/(.25-m*m)
if __name__=='__main__':
    F=B.Fl(B.Table(3,640,8192))
    for f in (.02,.05,.1,.15,.2,.25,.3,.35,.4,.45,.5,.52,.54,.6,.7,.8,.9,1.): print('density %.3f  uniform twist %.3f  with condensate %.2f  spin waves %.3f'%(f/2,direct(f),cond(F,f),waves(f)),flush=True)
