"""Table 1, program B (written separately, from the text of Section 5 only): upper bound for Y, lower bound for the number a of Theorem 3.1.
Outward rounding: every elementary operation on positive numbers has relative error <= 1.2e-16 and is followed by a factor (1 +- 5e-16);
sqrt is correctly rounded (IEEE); cos and arccos get an absolute margin 1e-15. All v in [v_1,1] and all even L >= 1000 at once.
usage: python3 constants_b.py [CASE NUMBERS]     (default: all, about two minutes, 40 MB)"""
import numpy as np, sys, math, resource
EU=1+5e-16; ED=1-5e-16
U=lambda x:x*EU
D=lambda x:x*ED
def grid(n1,n2,emin=1e-12,emid=0.02):
    a=np.geomspace(emin,emid,n1+1); b=np.linspace(emid,4.0,n2+1); e=np.concatenate([a,b[1:]]); e[0]=emin; e[-1]=4.0; return e
def Nup(t,m=16000):            # area fraction of {eps(p)<=t}: left Riemann sum of a decreasing function
    out=np.empty(len(t)); k=np.arange(m)/m
    for i,tt in enumerate(t):
        pm=math.acos(max(-1.0,1-tt/2))+1e-15 if tt<4 else math.pi+1e-15
        c=np.cos(pm*k)
        out[i]=(pm/m)*np.sum(np.arccos(np.clip(2-tt/2-c-2e-15,-1,1))+2e-15)*(1+1e-11)/(math.pi**2)*(1+1e-15)
    out=np.maximum.accumulate(out); out[t>=4.0]=0.5*(1+1e-15); return np.minimum(out,0.5*(1+1e-15))
def xlow_up(e):                # x(e)=arccos(1-e/2), via 2 asin(sqrt(e)/2)
    x=2*np.arcsin(np.minimum(np.sqrt(e)/2,1.0)); return x*(1-1e-14),x*(1+1e-14)
def F(l,beta,lam2,Kl):         # upper value of a(l)(1+rho)^2, l a lower bound; decreasing in l
    t=np.maximum(U(1-D(beta*l)),0.0)
    y=np.minimum(1.0,U(U(lam2*t)/D(Kl*l)))
    r=U(2.0/D(1+D(np.sqrt(np.maximum(D(1-y),0.0)))))
    return U(U(U(t*t)/l)*U(r*r))
def phi(A,B,s2):               # sqrt(e1)+sqrt(e2); s2=1-c^2 upper
    d=U(np.abs(A-B)); return U(np.sqrt(U(U(A+B)+U(2*np.sqrt(U(U(A*B)+U(s2/4*U(d*d))))))))
class G: pass
def setup(n1,n2):
    g=G(); g.e=grid(n1,n2); g.N=Nup(g.e); g.xl,g.xu=xlow_up(g.e); g.dx=np.maximum(g.xu[1:]-g.xl[:-1],0)
    g.La=[1000*1.02**k for k in range(351)]; assert g.La[-1]>1e6
    g.LA=np.array(g.La[:-1]); g.J=np.array([max(np.searchsorted(g.xl,2*math.pi/Lb)-1,0) for Lb in g.La[1:]]); return g
def secs(l1,l2,g1,g2):
    rm=lambda g,l: math.sqrt((1-g)**2+2*l*(1+g)-l*l)
    return [(l1,D(2*(1+g1)-l2)),(max(l1,D(1+g1-U(rm(g1,l2)))-1e-15),D(1+g1+D(rm(g1,l1))))]
def Yb(g,beta,l1,l2,g1,g2):
    Kl=D(1-U(beta*l2)); lo=g.e[:-1]; hi=g.e[1:]; tot=0; s2=U(g2*g2); z=0
    for mm,mp in secs(l1,l2,g1,g2):
        A=U(0.5*U(F(D(lo+mm),beta,l2,Kl)+F(D(8-hi+mp),beta,l2,Kl))); B=U(0.5*U(F(D(8-hi+mm),beta,l2,Kl)+F(D(lo+mp),beta,l2,Kl)))
        tot=tot+phi(A,B,s2)
        if l1>0:
            a0=U(0.5*U(F(np.array(mm),beta,l2,Kl)+F(np.array(D(8+mp)),beta,l2,Kl))); b0=U(0.5*U(F(np.array(D(8+mm)),beta,l2,Kl)+F(np.array(mp),beta,l2,Kl))); z+=float(phi(a0,b0,s2))
    tot=U(tot); q=np.maximum.accumulate(tot[::-1])[::-1]
    dq=q[:-1]-q[1:]
    bulk=0.5*(float(np.sum(dq*g.N[1:-1])*(1+1e-11)+q[-1]*g.N[-1])*(1+1e-11)+math.pi*math.sqrt(g.e[0])*1.001)
    cs=np.concatenate([np.cumsum((q*g.dx)[::-1])[::-1]*(1+1e-11),[0]]); ax=0
    ax=float(np.max(2/g.LA**2*q[g.J]+cs[g.J]/(math.pi*g.LA)))
    ax=max(ax*(1+1e-11),5.8e-5)
    return bulk+ax, 2*z*math.sqrt(l2)
def a_low(g,beta,dv,l1,l2,g1,g2):
    Y,z=Yb(g,beta,l1,l2,g1,g2); o2=1-beta*l2; o=math.sqrt(o2)
    f=(1+dv/2)/(2*beta*o2*(1+o)**2)
    a=0.5-(1-o)**2/(4*o)-beta*(5+g2)/2-2*beta*g2*(0.25+dv/((2-dv)*(1+dv/2)))-f*Y*Y
    return a-1e-12, f, 2*f*Y, z, Y
def lammax(g): return 1+g-math.sqrt(1+g*g)
def run(g,beta,dv,gmax,ng,ratio,lmin):
    best=9; arg=None; F_=T_=Z_=0; n=0
    gs=[gmax*i/ng for i in range(ng+1)]
    for i in range(ng):
        lm=lammax(gs[i+1])*(1+1e-14); ls=[0.0,min(lmin,lm)]
        while ls[-1]<lm: ls.append(min(ls[-1]*ratio,lm))
        for l1,l2 in zip(ls[:-1],ls[1:]):
            if l1==0 and l2>=lm*0.999 and i>0: pass
            r=a_low(g,beta,dv,l1,l2,gs[i],gs[i+1]); n+=1
            if r[0]<best: best=r[0]; arg=(l1,l2,gs[i],gs[i+1])
            F_=max(F_,r[1]);T_=max(T_,r[2]);Z_=max(Z_,r[3])
    return best,arg,F_,T_,Z_,n
if __name__=='__main__':
    g=setup(3000,12000)
    CASES=[(1,.1,(.12,),.067),(.9,.1,(.12,),.054),(.8,.1,(.13,),.040),(.7,.1,(.13,),.026),(.6,.1,(.14,),.011),(.7,.01,(.13,),.029),(.6,.01,(.13,),.018),(.5,.01,(.14,),.008)]
    ok=True
    for v,gm,betas,a in [CASES[int(k)] for k in sys.argv[1:] or range(len(CASES))]:
        R=[(run(g,b,2*(1-v),gm,16 if gm>.05 else 4,1.05,1e-8),b) for b in betas]
        r,b=max(R,key=lambda t:t[0][0]); good=r[0]>=a and r[2]<=1.53 and r[3]<=1.02 and r[4]<=7.4; ok&=good
        print('v_1=%.1f g_1=%.2f beta=%.3f: a >= %.5f (Table 1: %.3f), 2fY <= %.3f, f <= %.3f, momenta 0 and (pi,pi): %.3f <= 7.4, %d cells %s'%(v,gm,b,r[0],a,r[3],r[2],r[4],r[5],'ok' if good else 'NOT ENOUGH'),flush=True)
    print('memory %.0f MB'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1e6 if sys.platform=='darwin' else 1e3))); print('CONSTANTS B PASSED' if ok else 'CONSTANTS B FAILED')
