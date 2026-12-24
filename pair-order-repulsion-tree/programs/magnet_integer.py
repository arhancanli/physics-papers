"""The same inequality as magnet_float.py, written separately, in integer arithmetic (fixed point 2^-20, every division rounded to the safe side; cosines from an
integer Taylor series).  Reads only the multipliers.     usage: magnet_integer.py mult.json n bound"""
import json, sys, math, numpy as np, resource
from fractions import Fraction as F
m=json.load(open(sys.argv[1])); n=int(sys.argv[2]); S=1<<20
f=lambda x:F(str(x)); v,vz,r=f(m['v']),f(m['vz']),f(m['r']); assert r==1 and 0<vz<=v<1
al,be,bz=f(m['a']),f(m['b']),f(m['bz']); assert al+2*be+bz==1 and min(al,be,bz)>=0
ys=[float(x) for x in m['y']]; mu=[f(x) for x in m['mu']]; assert min(mu)>=0
PI=F(314159265358979323846,10**20)                        # pi = PI + e, 0 < e < 1e-20
def cosint(j):                                            # cos(pi j/n) within 2 units of 2^-60 -> floor, ceil at 2^-20
    j2=min(j,n-j); x=PI*j2/n; K=1<<70; xi=int(x*K); t=K; s=K; k=0
    while t: k+=2; t=t*xi//K*xi//K//((k-1)*k); s+= -t if k%4==2 else t
    if j2!=j: s=-s
    lo=(s-(1<<20))>>50; return lo, -((-(s+(1<<20)))>>50)
c=[cosint(j) for j in range(n+1)]; assert c[0][1]>=S and c[n][0]<=-S
hi=np.array([min(c[j][1],S) for j in range(n)],dtype=np.int64); lo=np.array([max(c[j+1][0],-S) for j in range(n)],dtype=np.int64)
up=lambda a,b:-((-a)//b)                                  # ceiling, b>0
def sc(x,u): x=x*S; return -((-x.numerator)//x.denominator) if u else x.numerator//x.denominator
VL,VU,ZL,ZU,AL,AU,BL,BU,CL,CU=[sc(x,u) for x in (v,vz,al,be,bz) for u in (0,1)]
def mul(a,b,u): return up(a*b,S) if u else (a*b)//S       # a>=0 constant, b array
def lin(cL,cU,x,u):                                       # one-sided c*x for c in [cL,cU]/S, c>=0
    p,q=cL*x,cU*x; w=np.maximum(p,q) if u else np.minimum(p,q); return up(w,S) if u else w//S
X,Y=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); X=X.ravel(); Y=Y.ravel(); PH,PL=hi[X]+hi[Y],lo[X]+lo[Y]
tot=[[0,0] for _ in range(4)]; Iq=0
for k in range(n):
    zH,zL=int(hi[k]),int(lo[k]); dH=3*S-PH-zH; dL=3*S-PL-zL; ok=np.ones(len(X),bool)
    if k==0: ok[(X==0)&(Y==0)]=False
    dH=np.where(ok,dH,S); assert dH.min()>0
    pm,zm=(PH+PL)/2/S,(zH+zL)/2/S; N=ys[0]*(2+float(v)*pm)+ys[2]*(2*float(v)+pm)+ys[1]*(1+float(vz)*zm)+ys[3]*(float(vz)+zm)
    q=np.maximum(np.rint(S*np.sqrt(np.maximum(N,2e-3)/((dH+dL)/2/S))),1).astype(np.int64)        # any positive integer is allowed
    GH=np.maximum(AU+lin(BL,BU,PH,1)+int(lin(CL,CU,np.int64(zH),1)),0); GL=np.maximum(AL+lin(BL,BU,PL,0)+int(lin(CL,CU,np.int64(zL),0)),0)
    Iq+=int(np.sum(np.where(ok,up(GH*q,S),0)))
    one=np.ones_like(PL)
    for i,(x,y) in enumerate(((2*S+lin(VL,VU,PL,0),2*S+lin(VL,VU,PH,1)),(one*(S+int(lin(ZL,ZU,np.int64(zL),0))),one*(S+int(lin(ZL,ZU,np.int64(zH),1)))),(2*VL+PL,2*VU+PH),(one*(ZL+zL),one*(ZU+zH)))):
        u=np.where(y>=0,up(up(GH*np.maximum(y,0),dH)*S,q),-(((GL*np.maximum(-y,0))//dL)*S//q))
        d=np.where(x>=0,((GL*np.maximum(x,0))//dL)*S//q,-up(up(GH*np.maximum(-x,0),dH)*S,q))
        tot[i][0]+=int(np.sum(np.where(ok,d,0))); tot[i][1]+=int(np.sum(np.where(ok,u,0)))
W=F(1,n**3); mean=[[F(a,S)*W,F(b,S)*W] for a,b in tot]; I=F(Iq,S)*W
# cell at the origin: 1-cos p >= 2p^2/pi^2; mean over the octant of 1/den there <= (pi^2/2)(pi/2) sqrt3 h /pi^3 = sqrt3 pi/(4n)
q0=F(max(1,int(n/2))); inv=F(1733,1000)*F(31416,10000)/(4*n); I+=q0*W
for i,x in enumerate((4,2,4,2)): mean[i][1]+=x*inv/q0
C=[[F(4),F(2),2*v,vz],[2*(1-v),1-vz,-2*(1-v),-(1-vz)]]; d=[F(3,4),F(0)]; base=[2*be,bz,F(0),F(0)]
Bx=[(F(0),F(1,4))]*2+[(F(-1,4),F(1,4))]*2; low=al/4-I/4+sum(a*b for a,b in zip(mu,d))
for i in range(4):
    cl,ch=[base[i]-mean[i][s]/4-sum(mu[t]*C[t][i] for t in (0,1)) for s in (1,0)]; low+=min(x*y for x in (cl,ch) for y in Bx[i])
need=F(sys.argv[3]) if len(sys.argv)>3 else F(0)
print("maxrss MB %.0f"%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6)); print("RESULT m2 >= %.5f %s %s (v=%s vz=%s n=%d)"%(float(low),"OK >" if low>need else "REFUSED <=",sys.argv[3] if len(sys.argv)>3 else 0,m['v'],m['vz'],n))
