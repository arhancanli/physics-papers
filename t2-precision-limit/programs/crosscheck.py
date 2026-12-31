# crosscheck.py LOGFOLDER [A]: recomputes the numbers of t2limit.log and budget.log by other routes (numpy and scipy, one thread, below 280 MB, floating point).
import numpy as np, re, resource, sys, time
from scipy.linalg import expm
from scipy.optimize import minimize
t0=time.time();good=True;T1,T2=.781,.065;U=T2/T1/16;a=open(sys.argv[1]+'/t2limit.log').read();b=open(sys.argv[1]+'/budget.log').read()
def test(name,cond,info=''):
    global good;good&=bool(cond);print(('ok ' if cond else 'BROKEN ')+name+': '+str(info),flush=True)
def info(d,N,W):   # what is left of d: last diagonal entry of a QR factorization
    s=np.sqrt(np.asarray(W,float));J=np.stack([np.concatenate([np.real(v)*s,np.imag(v)*s]) for v in list(N)+[d]],1);J[:,:-1]/=np.linalg.norm(J[:,:-1],axis=0)+1e-300;return float(np.linalg.qr(J,mode='r')[-1,-1]**2)
xg,wg=np.polynomial.legendre.leggauss(9);xg=(xg+1)/2;wg=wg/2
# A. spin-echo train: running integrals on a grid of train lengths, grid of pauses
rows=[tuple(map(float,x)) for x in re.findall(r'T2/T1 ([\d.]+) share ([\d.]+)  x ([\d.]+)  u ([\d.]+)',a)];t=np.linspace(0,12,24001);dt=t[1];cum=lambda f:np.concatenate([[0],np.cumsum((f[1:]+f[:-1])/2)*dt]);e=np.exp(-2*t);I0,I1,I2=cum(e),cum(t*e),cum(t*t*e);var=I2-I1**2/np.maximum(I0,1e-9);u=np.linspace(.2,4,1901);w=0
for r,v,x,y in rows:
    r=65/781 if abs(r-.0832)<1e-4 else r;S=16*var[::10,None]*(1-np.exp(-u))**2/(u+r*t[::10,None]);w=max(w,abs(S.max()-v))
test('A. spin-echo train, %d values of T2/T1, largest difference'%len(rows),len(rows)==8 and w<2e-4,'%.1e'%w)
if len(sys.argv)>2: sys.exit(print('RESULT ALL PASSED' if good else 'RESULT BROKEN'))   # second argument: test A only
SE=[v for r,v,x,y in rows if abs(r-.0832)<1e-4][0]
# B. constant drives with field spread: sum over 1201 offsets, derivatives by formula, three pairs of drives and their time shares optimized directly
def mean(s,q0,sT):
    q=q0+sT*np.linspace(-7,7,1201) if sT else np.array([q0]);p=np.exp(-np.linspace(-7,7,len(q))**2/2) if sT else np.ones(1);p=p/p.sum();n=1+q*q+s;f=(1-1j*q)/n;k=np.sqrt(s*T2/T1)
    return k*(p@f),k*(p@(f-1j*q/n-f*(2*q*q+s)/n)),-k*(p@(f*s/n)),k*(p@(-1j/n-f*2*q/n))
def design(v,sT):
    v=np.asarray(v);p=np.exp(v[6:9]-v[6:9].max());p=p/p.sum();X=[mean(np.exp(np.clip(v[i],-5,9)),v[3+i],sT) for i in range(3)];m,d,g=(np.array([x[i] for x in X]) for i in range(3));return info(d,[m,g],p)/U
def bestd(sH,st):
    sT=2*np.pi*sH*T2;o=(0,None)
    for v in st:
        for _ in range(2): r=minimize(lambda v:-design(v,sT),v,method='Nelder-Mead',options=dict(maxiter=900,maxfev=900,xatol=1e-5,fatol=1e-8));v=r.x
        if -r.fun>o[0]: o=(-r.fun,r.x)
    return o
sp=[tuple(map(float,x)) for x in re.findall(r'spread ([\d.]+) Hz \(times T2, in radians: [\d.]+\): share between ([\d.]+) and ([\d.]+)',a)];w=0;l=[];st=[[.7,2,0,1,.2,2.,1,0,-2],[1.5,-.5,3,1.5,0,0,1,0,0],[3,0,5,0,3,0,0,0,0]]
for sH,lo,hi in sp:
    v,x=bestd(sH,st);l.append(float(round(v,4)));w=max(w,lo-v,v-hi)
test('B. constant drives, %d field spreads, largest distance from the bracket'%len(sp),len(sp)==9 and w<2e-3,'%.1e %s'%(w,l))
cr=float(re.search(r'between 1 and 2 Hz: ([\d.]+) Hz',a)[1]);v=bestd(cr,st)[0];test('B. at the crossing %.2f Hz constant drives have the share of the train %.4f'%(cr,SE),abs(v-SE)<4e-3,'%.4f'%v)
# C. the pair with three extra drives, floating point formulas; order: scale, phase, T1, offset
s0=2.;q1=[float(x) for x in re.findall(r"units 1/T2\): \['([\d.]+)', '([\d.]+)', '([\d.]+)', '([\d.]+)'\]",a)[2]];l=[]
for ee in (0,.02,.05,.1):
    D=[(s0,1+ee,.475),(s0,-1+ee,.475),(9*s0,0,.05/3),(s0/4,0,.05/3),(4*s0,3,.05/3)];X=[mean(s,q,0) for s,q,_ in D];m,d,g,o=(np.array([x[i] for x in X]) for i in range(4));l.append(info(d,[m,1j*m,g,o],[p for *_,p in D])/U)
test('C. pair with three extra drives, wrong centre (T1/T2 = 12.5 and 12.015 have the same shares)',max(abs(x-y) for x,y in zip(l,q1))<2e-3,np.round(l,4))
# D. periodic pulse trains by matrix exponentials with all five unknowns: trains of budget.log, and balanced steady states with eight phase increments
def per(al,P,t1,t2,off):
    n=len(al);tau=P/n;A=np.array([[-1/t2,-off,0,0],[off,-1/t2,0,0],[0,0,-1/t1,1/t1],[0,0,0,0.]]);E=[expm(A*tau*x) for x in xg]+[expm(A*tau)];Q=np.eye(4);R=[]
    for x in al: c,s=np.cos(x),np.sin(x);R.append(np.array([[1,0,0,0],[0,c,s,0],[0,-s,c,0],[0,0,0,1.]]));Q=E[-1]@R[-1]@Q
    M=np.append(np.linalg.solve(np.eye(3)-Q[:3,:3],Q[:3,3]),1.);o=[]
    for r in R: Y=r@M;o+=[(e@Y)[0]+1j*(e@Y)[1] for e in E[:-1]];M=E[-1]@Y
    return np.array(o)
def five(al,P,offs):   # returns shares for T2 and T1
    k=1e-3;C=[[],[],[],[]]
    for of in offs:
        f=lambda x,y,z:per(al,P,T1*np.exp(x),T2*np.exp(y),of+z)
        for c,v in zip(C,(f(0,0,0),(f(0,k,0)-f(0,-k,0))/2/k,(f(k,0,0)-f(-k,0,0))/2/k,(f(0,0,.1)-f(0,0,-.1))/.2)): c.append(v)
    m,d,g,o=map(np.concatenate,C);W=np.tile(wg/len(al)/len(offs),len(al)*len(offs));return info(d,[m,1j*m,o,g],W)/U,info(g,[m,1j*m,o,d],W)/U
pt=re.findall(r'POINT weight of T1 ([\d.]+): share T2 (-?[\d.]+), share T1 (-?[\d.]+)',b);an=re.findall(r'ANGLES ([\d.]+) ([\d.]+) (.*)',b);w=0
for p,q in zip(pt,an): x=five(np.array(q[2].split(),float),float(q[1])*T1,[0.]);w=max(w,abs(x[0]-float(p[1])),abs(x[1]-float(p[2])))
test('D. %d optimized pulse trains, five unknowns, largest difference of a share'%len(pt),len(pt)==len(an)>0 and w<2e-3,'%.1e'%w)
w=0;l=[]
for TR,v,fl in re.findall(r'one flip angle, TR ([\d.]+) ms: best ([\d.]+) at flip (\d+)',a):
    TR=float(TR)/1e3;x=max(five([np.radians(int(fl))],TR,(2*np.pi*np.arange(8)/8+sh)/TR)[0] for sh in (0,np.pi/16,np.pi/8));l.append(float(round(x,4)));w=max(w,abs(x-float(v)))
test('D. balanced steady states with eight phase increments',len(l)==2 and w<2e-3,l)
# E. gradient-spoiled pair by configuration states (orders 0 to 180)
def epg(fl,inc,TR=.005,K=181):
    k=1e-3;t1=T1*np.exp([0,0,0,k,-k]);t2=T2*np.exp([0,k,-k,0,0]);E1=np.exp(-TR/t1)[:,None];E2=np.exp(-TR/t2)[:,None];F,H,Z=(np.zeros((5,K),complex) for _ in range(3));Z[:,0]=1;c,s=np.cos(fl/2)**2,np.sin(fl/2)**2;sa,ca=np.sin(fl),np.cos(fl)
    for n in range(int(8*T1/TR)):
        p=np.exp(1j*inc*(n*n%(2*720*720))/2);F,H,Z=c*F+p*p*s*H-1j*p*sa*Z,np.conj(p*p)*s*F+c*H+1j*np.conj(p)*sa*Z,-.5j*np.conj(p)*sa*F+.5j*p*sa*H+ca*Z
        S=F[:,0]*np.conj(p);F=F*E2;H=H*E2;Z=Z*E1;Z[:,0]+=1-E1[:,0];F[:,1:]=F[:,:-1].copy();H[:,:-1]=H[:,1:].copy();H[:,-1]=0;F[:,0]=np.conj(H[:,0])
    return S[0],(S[1]-S[2])/2/k,(S[3]-S[4])/2/k
def spo(fl,inc,known,TR=.005):
    t=xg*TR;D=np.exp(-t/T2);C=[[],[],[]]
    for sg in (1,-1):
        m,d,g=epg(np.radians(fl),sg*np.radians(inc))
        for c,v in zip(C,(D*m,D*(d+t/T2*m),D*g)): c.append(v)
    m,d,g=map(np.concatenate,C);return info(d,[m,1j*m]+([] if known else [g]),np.tile(wg/2,2))/U
g1,g2=map(float,re.search(r'flip 18 deg, TR 5 ms: ([\d.]+) with T1 known, ([\d.]+)',a).groups());h=[float(x) for x in re.search(r'T1 known: ([\d.]+) at flip (\d+) deg, increments \+-([\d.]+)',a).groups()]
l=[spo(18,2.,True),spo(18,2.,False),spo(h[1],h[2],True)];test('E. gradient-spoiled pair: two settings, T1 known, and T1 unknown',max(abs(x-y) for x,y in zip(l,(g1,g2,h[0])))<2e-3,np.round(l,4))
pk=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/(1048576 if sys.platform=='darwin' else 1024);good&=pk<280;print('time %d s, peak %d MB (limit 280)'%(time.time()-t0,pk));print('RESULT ALL PASSED' if good else 'RESULT BROKEN')
