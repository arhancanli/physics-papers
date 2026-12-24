"""Order of the pair magnet on Z^3 at zero field, T = 0: lower bound for m2 = lim M^-2 <(S^1_tot)^2>, double precision with a margin.
Bonds in the directions x,y,z with weights (1,1,r) and anisotropies (v,v,vz).  Step 1 (search) proposes multipliers, step 2 evaluates cell-wise one-sided sums
and subtracts a safety margin 1e-7 (the rounding of 1e6 terms is below 1e-9).     usage: magnet_float.py v vz r [n]     writes mult_v_r.json to the directory OUT."""
import numpy as np, sys, json, os
from scipy.optimize import linprog, minimize
v,vz,r=map(float,sys.argv[1:4]); n=int(sys.argv[4]) if len(sys.argv)>4 else 100
def mid(k):
    q=(np.arange(k)+.5)*np.pi/k; c=np.cos(q); a,b,z=np.meshgrid(c,c,c,indexing='ij'); m=a.ravel()>=b.ravel()-1e-15
    w=np.where(np.isclose(a.ravel(),b.ravel()),1.,2.)[m]; return a.ravel()[m],b.ravel()[m],z.ravel()[m],w/w.sum()
A,B,Z,W=mid(24); P=A+B; den=2-P+r*(1-Z)
def num(y,P=P,Z=Z): s,sz,t,tz=y; return s*(2+v*P)+t*(2*v+P)+r*sz*(1+vz*Z)+r*tz*(vz+Z)
C=np.array([[4,2*r,2*v,r*vz],[2*(1-v),r*(1-vz),-2*(1-v),-r*(1-vz)]]); d=np.array([(2+r)/4,0.])
box=[(0,.25),(0,.25),(-.25,.25),(-.25,.25)]
def inner(th,it=25):
    a,b=abs(th[0]),abs(th[1]); bz=1-a-2*b
    if bz<0: return -9,None,None
    G=np.maximum(a+b*P+bz*Z,0)*W; f=lambda y:a/4+2*b*y[0]+bz*y[1]-.5*np.sum(G*np.sqrt(np.maximum(num(y),1e-12)/den))
    cons=[dict(type='ineq',fun=lambda y,i=i:C[i]@y-d[i]) for i in (0,1)]
    x=min((minimize(f,y0,constraints=cons,bounds=box,method='SLSQP') for y0 in ([.09,.07,.16,-.06],[.08,.08,.08,.08])),key=lambda q:q.fun)
    return x.fun,x.x,(a,b,bz)
o=minimize(lambda th:-inner(th)[0],[.35,.2],method='Nelder-Mead',options=dict(maxiter=60,xatol=1e-3,fatol=1e-5)); val,ys,(a,b,bz)=inner(o.x)
a,b=round(a,3),round(b,3); bz=round(1-a-2*b,3); ys=np.round(ys,4)
print("float optimum m2=%.5f a,b,bz=%s y*=%s"%(val,(a,b,bz),ys))
# step 2: one-sided sums, slab by slab in z, x>=y by symmetry (memory below 60 MB)
h=np.pi/n; e=np.cos(np.arange(n+1)*h); lo,hi=e[1:],e[:-1]; w0=1/n**3
ix,iy=np.triu_indices(n); ww=np.where(ix==iy,1.,2.)*w0; PL,PH=lo[ix]+lo[iy],hi[ix]+hi[iy]
S=np.zeros((4,2)); Iq=0.
for k in range(n):
    zL,zH=lo[k],hi[k]; dH=2-PH+r*(1-zH); dL=2-PL+r*(1-zL); w=ww.copy()
    if k==0: w[0]=0; dH[0]=1.
    q=np.sqrt(np.maximum(num(ys,(PL+PH)/2,(zL+zH)/2),2e-3)/((dL+dH)/2)); GH=np.maximum(a+b*PH+bz*zH,0); GL=np.maximum(a+b*PL+bz*zL,0)
    Iq+=np.sum(w*GH*q); uH,uL=w*GH/dH/q,w*GL/dL/q
    for m,(x,y) in enumerate(((2+v*PL,2+v*PH),(r*(1+vz*zL)*np.ones_like(PL),r*(1+vz*zH)*np.ones_like(PL)),(2*v+PL,2*v+PH),(r*(vz+zL)*np.ones_like(PL),r*(vz+zH)*np.ones_like(PL)))):
        S[m,0]+=np.sum(np.where(x>=0,uL*x,uH*x)); S[m,1]+=np.sum(np.where(y>=0,uH*y,uL*y))
q0=float(np.sqrt(num(ys,2.,1.)/((2+r)*h*h/4)))             # cell at the origin
inv=np.pi**2/2/min(1,r)*np.pi*np.sqrt(3)*h/2/np.pi**3      # its share of the mean of 1/den, den >= min(1,r)*2|p|^2/pi^2
I=Iq+q0*w0
for m,x in enumerate((4.,2*r,4.,2*r)): S[m,1]+=x*inv/q0
Ps,Pz,Qt,Qz=S
const=a/4-I/4; lo_c=np.array([2*b-Ps[1]/4,bz-Pz[1]/4,-Qt[1]/4,-Qz[1]/4]); hi_c=np.array([2*b-Ps[0]/4,bz-Pz[0]/4,-Qt[0]/4,-Qz[0]/4]); c=(lo_c+hi_c)/2
L=linprog(c,A_ub=-C,b_ub=-d,bounds=box); mu=-L.ineqlin.marginals; mu=np.maximum(np.round(mu,5),0)
rl,rh=lo_c-mu@C,hi_c-mu@C; low=const+mu@d+sum(min(x*yb for x in (rl[i],rh[i]) for yb in box[i]) for i in range(4))-1e-7
print("multipliers",mu,"coefficient widths",np.round(hi_c-lo_c,5)); print("RESULT m2 >= %.5f  (v=%g vz=%g r=%g n=%d)"%(low,v,vz,r,n))
import resource; print('maxrss MB %.0f'%(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/1e6))
json.dump(dict(v=sys.argv[1],vz=sys.argv[2],r=sys.argv[3],a=a,b=b,bz=bz,y=list(map(float,ys)),mu=list(map(float,mu))),open(os.path.join(os.environ.get('OUT','.'),'mult_%s_%s.json'%(sys.argv[1],sys.argv[3])),'w'))
