# Floating-point search for the boxes and trial numbers (a,vt) that cert_a.py certifies.  No part of the proof.
# usage: search_a.py   writes boxes_a.json in the current folder (about four minutes)
# Notation: omega=1-C(q), N(omega)=|{1-C<=omega}|, eta=a f^(2/d), t=vt r, y=(G-(S^2-m^2))/r^2.
import numpy as np, sys, math
SL=1e-9          # outward slack (relative) covering floating point
def table(d,n,nb=20000):
    e=np.linspace(0,1,nb+1)          # bin edges for omega in [0,1]
    c=np.cos(np.arange(n)*np.pi/n)   # left end of each cell = largest cosine = smallest omega
    h=np.zeros(nb+1)
    if d==2:
        for i in range(n):
            w=1-(c[i]+c)/2; h+=np.histogram(w[w<=1],bins=nb+1,range=(-0.5/nb,1+0.5/nb))[0]
    else:
        c2=(c[:,None]+c[None,:]).ravel()
        for i in range(n):
            w=1-(c[i]+c2)/3; h+=np.histogram(w[w<=1],bins=nb+1,range=(-0.5/nb,1+0.5/nb))[0]
    cum=np.cumsum(h)/n**d            # cells with omega_min <= e_k+0.5/nb
    return e,cum                      # N(omega) <= cum[ceil(omega*nb)]
class NN:
    def __init__(s,d,n): s.d=d; s.e,s.c=table(d,n); s.nb=len(s.e)-1
    def K(s,om):       # N(x)<=K(om)*x^(d/2) for x<=om
        d=s.d; Q=np.arccos(np.maximum(1-d*np.minimum(om,2/d),-1))**2
        k={2:1/(4*math.pi),3:1/(6*math.pi**2)}[d]*(2*d)**(d/2)
        return np.where(Q<11.9, k*np.maximum(1-Q/12,1e-3)**(-d/2), 1e9)*(1+SL)
    def up(s,om):      # upper bound of N(om), om in [0,1]
        g=s.c[np.minimum(np.ceil(om*s.nb*(1+1e-12)).astype(int),s.nb)]
        return np.minimum(g,s.K(om)*om**(s.d/2))*(1+SL)
def box(nn,S,s,th,f1,f2,y1,y2,a,vt,nv=500):
    d=nn.d; p=2/d
    # lower bound of L
    L=a*(2-s*(2-f1))-max(f2**(1-p)*(1-y1) if d==3 else (1-y1),0)
    if y1==-1.: L=a*(2-s*(2-f1))-(f2**(1-p) if d==3 else 1.)-th/(2*d); y2=0.     # energies below the product state (T>0), y in [y_min,0]
    # upper bounds for b(v): g/n, coefficient functions
    gn=(1+max(y2,0)*f2/(2-f2))/s
    vm=min(a,f1**(-p)*1.0) if f1>0 else a   # omega<=1: beyond it C<0, but (a-v)_+ requires eta<=1
    if f2**p*a>1: return -9.
    v=np.concatenate([[0],np.concatenate([np.geomspace(1e-6*a,.02*a,nv//4)[:-1],np.linspace(.02,1,nv-nv//4)**1.0*a])]); vl=v[1:-1]; 
    # Psi=gn*[(4-8f)+st/(omega)], st=f[4+2vt+2y/vt]+f^2[2+2y-2vt-2y/vt]+(1-f)th f^(2/3)/(d vt)
    def st_over(fa,fb,yy):  # upper bound of st/f^(2/d) on [fa,fb]
        A1=4+2*vt+2*yy/vt; A2=2+2*yy-2*vt-2*yy/vt
        r=fb**(1-p)*A1 + (max(A2,0)*fb**(2-p) + min(A2,0)*fa**(2-p))
        if th: r+=th/(d*vt)*(1-fa)
        return r
    yy=max(y2,0); st=st_over(f1,f2,yy)
    c0=max(4-8*f1,0) if f1<.5 else 4-8*f1
    # (ii): zeta_ii/S^2=4g-4-4/S+8(1-f)^2, minus (4-8f): with g>=f(2-f)+y1 f^2 : = -4/S + f^2(4+4 y1) (exact algebra)
    ylo=max(y1,0) if y1!=-1. else -th/(2*d)*f1**(-1/3) if f1>0 else -1e9
    e2=-4/S+4*f1**2*(1+ylo) if f1>0 else -1
    if e2>0:            # zeta gains e2: M/(2dS^2) loses (1-omega)e2 : const +e2 on omega-part, -e2 on the rest
        c0=c0+e2; st=st-e2/f1**p*(f1/f2)**p
    st=max(st,0.)
    Tt=th*S*f2/math.log(2*S+1)*gn/(2*d) if th else 0.
    Psi=np.maximum(gn*(c0+st/vl),0) if c0>=0 else np.maximum((1+0*vl)*gn*(st/vl)+c0/s*(1-(th/(2*d) if y1==-1. else 0)),0)   # c0<0: use the smallest g/n
    b=.5*np.sqrt(Psi)+Tt/vl-(1-f2)
    phi=np.maximum(b,0)*(a-vl)
    lo=f1 if f1>0 else None
    om=f2**p*v[1:]
    if lo: Nt=np.minimum(nn.up(np.minimum(om,1))/f1, nn.K(om)*v[1:]**(d/2))
    else: Nt=nn.K(om)*v[1:]**(d/2)
    Nt=np.maximum.accumulate(Nt)
    R=(phi*np.diff(Nt)).sum()
    v1=v[1]; K=float(nn.K(np.array([f2**p*v1]))[0])
    R+=a*(.5*math.sqrt(gn)*(math.sqrt(max(c0,0))*K*v1**(d/2)+math.sqrt(st)*K*d/(d-1)*v1**((d-1)/2)) + (Tt*K*3*math.sqrt(v1) if d==3 else 0))
    return L-R*(1+1e-7)/S
def solve(nn,S,s,th,f1,f2,y1,y2):
    best=(-9,)
    o=math.sqrt(max(max(y2,0)+(th*max(f1,1e-9)**(-1/3)/(2*nn.d) if th else 0),1e-6)); vts=sorted({min(1.,max(.01,o*q)) for q in (.6,.8,1.,1.25,1.6)}|{1.})
    m=min(12.,f2**(-2/nn.d))
    for a in np.linspace(.05,1,24)*m:
        for vt in vts:
            x=box(nn,S,s,th,f1,f2,y1,y2,a,vt,400)
            if x>best[0]: best=(x,a,vt)
    return best
def run(d,S,s,th,fs,ys,n):
    nn=NN(d,n); worst=(9,); cnt=0; bad=[]; OUT=[]
    st=[(fs[i],fs[i+1],ys[j],ys[j+1],0) for i in range(len(fs)-1) for j in range(len(ys)-1)]
    if th: st+=[(fs[i],fs[i+1],-1.,0.,0) for i in range(len(fs)-1)]
    while st:
        f1,f2,y1,y2,k=st.pop(); x=solve(nn,S,s,th,f1,f2,y1,y2); 
        if x[0]>0:
            x=(box(nn,S,s,th,f1,f2,y1,y2,x[1],x[2],2000),)+x[1:]
        if x[0]>1e-6: cnt+=1; OUT.append([float(z) for z in (f1,f2,y1,y2,x[1],x[2])]); worst=min(worst,(x[0],f1,f2,y1,y2)+x[1:])
        elif k>=7: bad.append((f1,f2,y1,y2,x[0]))
        else:
            if k%2==0 and f1>0 or y1==-1.: fm=(f1+f2)/2; st+=[(f1,fm,y1,y2,k+1),(fm,f2,y1,y2,k+1)]
            else: ym=(y1+y2)/2; st+=[(f1,f2,y1,ym,k+1),(f1,f2,ym,y2,k+1)]
        if len(bad)>5: break
    print('d',d,'S>=',S,'s',s,'theta',th,'f<=',fs[-1],'boxes',cnt,'smallest L-R %.4f at'%worst[0],['%.4g'%z for z in worst[1:]],'FAILED' if bad else 'all boxes pass',bad[:3],flush=True)
    return dict(d=d,S=S,s=s,theta=th,top=float(fs[-1]),boxes=OUT,failed=len(bad))
F=lambda top:[0,1e-5,1e-4]+list(np.geomspace(1e-3,.05,12))+list(np.arange(.1,top-1e-9,.05))+[top]
Y=[0,.02,.05,.1,.2,.3,.5,.75,1]
JOBS=[(3,1.,.5,0.,1.,200),(2,1.5,.5,0.,1.,4000),(3,1.,.35,.2,1.,200),(3,.5,.35,0.,.5,200),(3,.5,.3,.02,.5,200)]
if __name__=='__main__':
    import time;t0=time.time()
    J=JOBS if len(sys.argv)<2 else [tuple(float(z) if i not in (0,5) else int(z) for i,z in enumerate(q.split(','))) for q in sys.argv[1:]]
    import json; res=[]
    for d,S,s,th,top,n in J:
        res.append(run(d,S,s,th,F(top),Y,n)); print('  time %.0f s'%(time.time()-t0),flush=True)
    if len(sys.argv)<2: json.dump(res,open('boxes_a.json','w'))
