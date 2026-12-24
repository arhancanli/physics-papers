# The sum of Appendix A.8 a second time, double precision, another program than block2_sum.py; the parameters c1, s, theta1 are optimised.
# usage: six_sum.py  (reads blockII.json)
import json,sys
from math import exp,log,sqrt,comb,pi,factorial as fac
BETA=0.2527310098587          # Watson: 0.25273100985866..., rounded up
def walks(n): return 0 if n%2 else comb(n,n//2)*sum(comb(n//2,k)**2*comb(2*k,k) for k in range(n//2+1))
W=[walks(n) for n in range(61)]
def ubar(c1,th,J=60):         # upper bound of int M^2/(l(1-th M^2)), M=1-c1 l = c0+c1 a
    c0=1-6*c1; m=[c0*c0,2*c0*c1,c1*c1]+[0.]*J; h=[]                    # H=M^2/(1-th M^2): power series in a by division
    for j in range(J+1): h.append((m[j]+th*((m[1]*h[j-1] if j>0 else 0)+(m[2]*h[j-2] if j>1 else 0)))/(1-th*m[0]))
    H6=1/(1-th); s=0.; tot=0.
    for j in range(J+1):
        s+=h[j]*6.**j; g=max(H6-s,0.)/6.**(j+1); tot+=g*W[j]
    return H6*BETA-tot*(1-1e-12)
def star(om,nu): 
    al=nu/(2*om); return max([.5*om*(al+sqrt(al*al*(2*m+1)**2+12-m*(m+1))) for m in (0,1,2)]+[1.5*nu])
NC={1:96,2:1956,3:48228}; NC4=1590; NP=167
CACHE={}
def evaluate(T,lam,c1,s,th,show=False):
    y=T['y']; q=12*lam*T['Im']; d=[T['d'][n]*lam**n for n in range(13)]
    def tail(u,p): return sum(T['d'][0]*(n+1)**(1+p)*q**n*u**(n+1) for n in range(13,60))+T['d'][0]*2*(60*q*u)**60*0
    assert q<.2
    if lam not in CACHE:
        A=lambda u:2*lam*(sum(d[n]*u**(n+1) for n in range(13))+tail(u,0)); B1=lambda u:2*lam*(sum((n+1)*d[n]*u**(n+1) for n in range(1,13))+tail(u,1)); B0=lambda u:B1(u)+2*lam*d[0]*u
        dD=A(1.)/2; vs=48*dD/T['kaplo']; b11=exp(2*vs*B1(1.))
        def Phi(v,u):
            k1=2*lam*d[0]*v; P=0.
            for _ in range(500):
                Pn=v*b11*B1(u*exp(k1)*(1+P))*(1+1e-9); done=Pn-P<1e-15; P=Pn
                if done: break
            assert P<1; return (exp(k1)-1)*u+P
        ww=exp(.1); rq=1.
        for _ in range(300):
            rn=1/(1-Phi(vs,ww*rq)/rq); done=abs(rn-rq)<1e-13; rq=rn
            if done: break
        rq*=1+1e-9; ce=1/(1-vs*B0(ww)/ww/.1); f=Phi(vs,ww)
        S2=2*lam/vs*(sum(d[n]*ww**(n+1)*((1+f)**(n+1)-1) for n in range(13))+tail(ww*(1+f),0))
        u=ww*rq; P=max(.5*A(2*u*(1+Phi(vs,2*u))),Phi(2*vs,u)/(2*vs)); Esl=.5*ce*(S2+P*P); e=24*Esl/T['kaplo']; z=T['z0']/(1+e)
        CACHE[lam]=(e,z,vs,rq,ce)
    e,z,vs,rq,ce=CACHE[lam]
    # dressed Hamiltonian
    def Hb(n):
        c=NC.get(n) or (n+2)*3*prod(5*j+6 for j in range(1,n+1)); return c*12*(2*y)**n/fac(n)*lam**(n+1)
    H=[0]+[Hb(n) for n in range(1,40)]; hs=2*sum(H); eo,ge=T['eo'],T['ge']; ns=T['ns']
    Po=sqrt(54)*ns*lam**2; Pe=sqrt(15*T['nsE']**2+36*T['nE']**2)*lam**2; h3=sum(H[2:])
    a11=eo-hs-12*lam*T['tauP']-10*H[1]; a12=-12*lam*T['tauP']-144*lam-10*H[1]; a21=-144*lam-10*H[1]; a22=ge-hs-10*H[1]; D=a11*a22-a12*a21; assert D>0 and a11>0 and a22>0
    b1,b2=2*(Po+h3),2*(Pe+h3); ro=(b1*a22-a12*b2)/D; re=(a11*b2-a21*b1)/D; r=ro+re; r2=ro*ro+re*re
    roo=ro
    for _ in range(300): roo=min(roo,2*(lam*(120*(roo+ro)+max(24*(roo+ro),12*sqrt(2)*re))+2*ns*lam**2+2*H[1]*(ro+2*r)+lam**3*NP*6*(2*y)**2+4*H[2]*r+2*sum(H[3:]))/(2*eo-2*hs))
    # balance
    c0=1-6*c1; m2=c0*c0+6*c1*c1; X=6*th*s*m2; g=s*c0*c1; al=T['al']; om=s*c0*c0-2*z*c0*c1; assert om>0
    nu=4*g+2*al*s*c0*c0+24*z*th*s*c0*c0*c1*c1; v=sqrt(1+X); N=8; us=[ubar(c1,th*k/N) for k in range(N+1)]; tI=th/N*(sum(us)-.5*(us[0]+us[-1])); R={}
    R['gain']=.5*z*c0*c0*(1-r2)*log(1+X)/X*th; R['noise']=-z/(8*s)*tI; R['star']=-th*star(om,nu); R['star2']=-6*th*s*c1*c1*star(1,2*al); R['unequal']=-3*th*s*m2*(v-1)/(v*(v+1))
    R['g2']=-72*g*g*th*th*(1+4*z*c0*c1*th); R['alpha']=-6*al*th*g-1.5*al*X*th*s*m2
    Y2=2*(1-sqrt(1-th)); sig=T['kaplo']/2; Dn=[T['d'][n]/sig*lam**n for n in range(13)]; DN=[T['n0']]+Dn[1:]; yy=2*y*lam
    rN=lambda N:Dn[N]+sum(DN[n]*prod(5*(n+j)+1 for j in range(1,N-n+1))*yy**(N-n)/fac(N-n) for n in range(N))
    p=2*max(q,12*y*lam); assert p<.5; tl=T['d'][0]/sig*sum((N+1)**2*p**N for N in range(13,400))
    R['PP']=-z*Y2/sqrt(2)*(lam**2*T['d2pp']/sig+Dn[1]*yy+3*T['n0']*yy**2+sum(rN(N) for N in range(4,13))+tl)
    R['Q']=-z*Y2*(sqrt((T['cLE']*re)**2+(T['cO']*ro)**2+(T['cR']*re)**2)*(1+.5*m2)+r*sum(rN(N)*(sqrt(2*(N+1))+2*m2*(N+1)**1.5) for N in (1,2,3)))
    G=th*s*m2/(.5*lam**2*T['J0lo']); y3=12*(2*y)**3/6*lam**4
    R['d1']=-G*288*lam*(2*sqrt(2)*roo*re+2*ro*ro); R['d2']=-G*(225*ns*lam**2*roo+12*re*lam**2*(4.25*T['ne']+.75*T['nee'])+18*H[1]*r2); R['d3']=-G*8*H[2]*(2*ro+4*r2)
    R['d4']=-G*(2*NC4*y3+10*H[3]*(2*ro+5*r2)); R['d5']=-G*(12*H[4]*(2*ro+6*r2)+sum(2*(n+2)*H[n] for n in range(5,40)))
    a=sum(R.values())
    if show: print('lambda=%.2e c1=%.4f s=%.4f theta1=%.3f : a=%.6f | zeta=%.5f e=%.3e v*=%.4f rq=%.5f ce=%.5f ro=%.3e re=%.3e roo=%.3e'%(lam,c1,s,th,a,z,e,vs,rq,ce,ro,re,roo)); print('   '+' '.join('%s %.6f'%kv for kv in R.items()),flush=True)
    return a,z,s
def prod(it):
    r=1
    for x in it: r*=x
    return r
if __name__=='__main__':
    T=json.load(open('blockII.json'))
    from scipy.optimize import minimize
    for lam,p in ((1e-4,(.0473,.1355,.055)),(5e-5,(.0476,.138,.105)),(2e-5,(.0476,.138,.115))): evaluate(T,lam,*p,True)
    print('optimised'); best={}
    for lam in (5e-5,8e-5,1e-4,1.15e-4,1.25e-4,1.3e-4):
        def f(p):
            try: return -evaluate(T,lam,p[0]/100,p[1]/10,p[2]/10)[0]*1e3 if .01<p[2]<9 else 9.
            except (AssertionError,OverflowError,ValueError): return 9.
        o=min((minimize(f,x0,method='Nelder-Mead',options=dict(xatol=1e-3,fatol=1e-6,maxiter=160)) for x0 in ((4.6,1.4,1.5),(4.7,1.4,.4),(4.7,1.33,.06))),key=lambda o:o.fun)
        evaluate(T,lam,o.x[0]/100,o.x[1]/10,o.x[2]/10,True)
    print('RESULT six_sum done')
