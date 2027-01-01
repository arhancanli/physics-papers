"""Checks of the paper: closed formulas, random bodies, the table, and controls that must fail. Floating point."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from flash_fv import *; import flash_fv as F
bad = 0
def ok(name, cond, text=""):
    global bad; bad += not cond; print(("ok    " if cond else "WRONG ")+name+"  "+text, flush=True)
def must_fail(name, cond, text=""):       # cond = the false statement; it has to come out false
    global bad; bad += bool(cond); print(("control fails as it must: " if not cond else "WRONG, CONTROL PASSED: ")+name+"  "+text, flush=True)
def formula(layers):                       # area = C int m(1-m) d(resistance), exact for layers
    C=sum(d*c for d,k,c,q in layers); m=0; A=0; R=0
    for d,k,c,q in layers:
        p=d*c/C; A+=d/k*(m*(1-m)+p*(1-2*m)/2-p*p/3); m+=p; A+=q*m*(1-m); R+=d/k+q
    return C*A, R, C
def bend(B):                               # largest upward bend of ln(deficit) while the deficit is between .95 and .02, in units of 1/t_half^2
    h=B.half(); t=np.linspace(.02,12,1200)*h; D=B.deficit(t); i=(D<.95)&(D>.02); y=np.log(np.where(D>0,D,1)); d2=(y[2:]-2*y[1:-1]+y[:-2])/(t[1]-t[0])**2*h*h
    j=i[1:-1]&i[2:]&i[:-2]; return d2[j].max()
ok("constants", abs(C1-.75452)<1e-5 and abs(C2-1.20135)<1e-5, "uniform t_half %.6f, 2e x = %.5f, 6/ln2 x = %.5f" % (F.UNIF, C1, C2))
S=lambda d,q:[(d,1/q,1,0),(1-2*d,1,1,0),(d,1/q,1,0)]
table=[("uniform",[(1,1,1,0)]),("skins .05, 20 times worse",S(.05,20)),("skins .05, 100 times worse",S(.05,100)),("skins .01, 1000 times worse",S(.01,1000)),
 ("one skin .05, 100 times worse",[(.05,.01,1,0),(.95,1,1,0)]),("glue line in the middle, as resistive as the disc",[(.5,1,1,1),(.5,1,1,0)]),("glue line in the middle, 1000 times the disc",[(.5,1,1,1000),(.5,1,1,0)]),
 ("light core, half of the heat capacity in two thin faces",[(.005,1,50,0),(.99,1,1/.99,0),(.005,1,50,0)]),("light core, nine tenths in two thin faces",[(.005,1,90,0),(.99,1,.2/.99,0),(.005,1,90,0)])]
print("%-58s half/steady area/steady half/area 60-80:20-60" % "TABLE layers")
for n,l in table:
    B=slab(l,100); A,R,C=formula(l); print("%-58s %8.3f %9.3f %9.3f %9.3f" % (n,khalf(B)*B.R,karea(B)*B.R,khalf(B)/karea(B),pace(B)[0]))
    if abs(B.area/A-1)>2e-3 or abs(B.R/R-1)>1e-6: ok("area formula "+n,False,"%g %g %g %g"%(B.area,A,B.R,R))
ok("area from the modes = C int m(1-m) dR in all rows", True)
rng=np.random.default_rng(1); ra=[];rh=[];te=[];cu=[];be=[];pa=[];tt=[];lossy=[]
for _ in range(300):
    m=rng.integers(1,7); d=rng.dirichlet(np.ones(m))
    while d.min()<.02: d=rng.dirichlet(np.ones(m))
    l=[(x,10**rng.uniform(-3,0),10**rng.uniform(-2,0),(10**rng.uniform(-2,2) if rng.random()<.3 and j<m-1 else 0)) for j,x in enumerate(d)]
    B=slab(l,14); k=1/B.R; RC=B.R*B.C; ra.append(karea(B)/k); rh.append(khalf(B)/k); te.append(khalf(B)/karea(B)); cu.append(abs(B.area/np.sum(1/B.l)-1)); be.append(bend(B)); pa.append(pace(B))
    t=np.geomspace(1e-3,3,200)*RC; tt.append((B.deficit(t)*t).max()*4*e/RC)
    Q=slab(l,14,loss=10**rng.uniform(-3,1)/B.R); Q.scale=RC; lossy.append(Q.half()/RC)
ok("300 layered discs, theorem 1", min(ra)>=2/3 and min(rh)>=C1 and max(tt)<=1, "area/steady min %.4f, half/steady min %.4f, largest deficit x 4et/RC %.4f" % (min(ra),min(rh),max(tt)))
ok("300 layered discs, theorem 2", max(te)<=C2 and max(cu)<1e-5 and max(be)<1e-5 and np.max(pa)<=1+1e-6, "half/area %.4f to %.4f, area = sum 1/lambda to %.0e, largest upward bend %.0e, pace 60-80:20-60 %.2f to %.2f, 90-98:50-90 %.2f to %.2f" % (min(te),max(te),max(cu),max(be),*np.array(pa).min(0)[:1],*np.array(pa).max(0)[:1],np.min(pa,0)[1],np.max(pa,0)[1]))
print("      uniform disc: pace %.3f and %.3f, half/area 1" % pace(slab([(1,1,1,0)],100)))
ok("same discs with heat loss at both faces (no proof)", max(lossy)<1/(2*e), "largest t_half/RC %.4f < %.4f" % (max(lossy),1/(2*e)))
U=[slab([(1,1,1,0)],100,loss=h) for h in (.01,.1,1)]; 
for u in U: u.scale=1.
print("      uniform disc, loss x thickness/k per face .01, .1, 1: half-time value %.3f %.3f %.3f of the true one" % tuple(F.UNIF/u.half() for u in U))
ra=[];rh=[];tt=[];pl=[];st=[]
for _ in range(250):
    nx,nz=int(rng.integers(3,9)),int(rng.integers(3,9)); W=10**rng.uniform(-.5,1); a,b=rng.uniform(0,3),rng.uniform(0,2); K=10**-rng.uniform(0,a,(nx,nz)); H=10**-rng.uniform(0,b,(nx,nz)); X=np.where(rng.random((nx,nz))<.25,10**rng.uniform(-1,3),0)
    at=lambda Y:(lambda x,z,*q:Y[min(int(x/W*nx),nx-1),min(int(z*nz),nz-1)]); f=r=None
    if rng.random()<.5: f=rng.dirichlet(np.ones(nx)*.5); r=rng.dirichlet(np.ones(nx)*.5)
    B=sheet(nx,nz,W,at(K),at(H),at(X),f,r); RC=B.R*B.C; t=np.geomspace(1e-3,3,200)*RC
    ra.append(B.area/RC); rh.append(B.half()/RC); tt.append((B.deficit(t)*t).max()*4*e/RC)
    if f is None: pl.append(B.R/B.plates(B.top,B.bot)); st.append(B.R/B.straight)
ok("250 random bodies with cracks, any patterns, theorem 1", max(ra)<=.25 and max(rh)<=1/(2*e) and max(tt)<=1, "largest area/RC %.4f, t_half/RC %.4f, deficit x 4et/RC %.4f" % (max(ra),max(rh),max(tt)))
ok("resistance at uniform flux >= between plates", min(pl)>=1-1e-9, "ratio %.4f to %.1f" % (min(pl),max(pl)))
ok("resistance at uniform flux <= loss of the straight flow", max(st)<=1+1e-9, "ratio %.3f to %.4f" % (min(st),max(st)))
one=lambda x,z:1.
def columns(k2,p=.5): return sheet(20,20,40,lambda x,z:1. if x>40*p else k2,one,side=lambda x,z:1e-2 if abs(x-40*p)<1.01 else 1.)
print("%-58s half/plates area/plates half/area  half/uniform flux  60-80:20-60  90-98:50-90" % "TABLE sideways")
def row(n,B):
    q=B.plates(B.top,B.bot); v=(khalf(B)*q,karea(B)*q,khalf(B)/karea(B),khalf(B)*B.R)+pace(B); print("%-58s %8.3f %10.3f %10.2f %10.3f %14.2f %12.2f" % ((n,)+v)); return v
T=[row("delamination under %g of the face, disc 16 thick wide"%p,delam(p)) for p in (.25,.5,.6,.7)]; row("delamination under .6, disc 4 thick wide",delam(.6,4.)); row("delamination under .6, disc as wide as thick",delam(.6,1.)); row("two columns, k 1 and .1",columns(.1)); row("two columns, k 1 and .01",columns(.01))
B=delam(.6,nz=24,h0=.03,q=1.25); q=B.plates(B.top,B.bot); ok('finer grid, delamination .6', abs(khalf(B)*q/T[2][0]-1)<.03 and abs(karea(B)*q/T[2][1]-1)<.03, 'half/plates %.4f against %.4f, area/plates %.4f against %.4f' % (khalf(B)*q,T[2][0],karea(B)*q,T[2][1]))
low=[];n=0
while n<250:
    m=int(rng.integers(2,9)); W=10**rng.uniform(0,1.5); K=10**-rng.uniform(0,rng.uniform(0,2),(m,3)); X=np.where(rng.random(m)<.4,10**rng.uniform(-1,3),0); i=lambda x:min(int(x/W*m),m-1)
    B=sheet(4*m,9,W,lambda x,z:K[i(x),min(int(3*z),2)],one,lambda x,z,h:X[i(x)] if abs(z-.5)<h/4 else 0.); n+=1; q=B.plates(B.top,B.bot)
    if khalf(B)*q<C1: low.append((khalf(B)/karea(B),bend(B),khalf(B)*q)+pace(B))
L=np.array(low); print("      250 random discs uneven sideways: %d read below .7545 of the plate value; of these %d have half/area above 1.2014 (smallest %.3f), %d have an upward bend, %d fail the 20-60-80 rule, %d the 50-90-98 rule, %d pass all three numerical rules" % (len(L),(L[:,0]>C2).sum(),L[:,0].min(),(L[:,1]>1e-3).sum(),(L[:,3]>1).sum(),(L[:,4]>1).sum(),((L[:,0]<=C2)&(L[:,3]<=1)&(L[:,4]<=1)).sum()))
ok("plate value is no floor, uniform-flux value is", T[3][0]<.1 and T[3][3]>=C1)
x=.805; B=Body([x/2,1-x,x/2],[(0,1,2.),(1,2,2.)],np.array([1.,0,0]),np.array([0,0,1.]))
must_fail("'half-time value never below .80 of the steady value'", khalf(B)*B.R>=.80, "three lumps: %.4f"%(khalf(B)*B.R))
must_fail("'never below .7545 of the value between isothermal plates'", T[2][0]>=C1, "%.3f"%T[2][0])
must_fail("'half/area at most 1.2014' for a delaminated disc", T[2][2]<=C2, "%.2f"%T[2][2])
r=np.zeros(20); r[:10]=.1; B=sheet(20,20,40,lambda x,z:1. if x>20 else .05,one,r=r); f=sheet(20,20,40,lambda x,z:1. if x>20 else .05,one)
must_fail("the 20-60-80 rule for a delaminated disc", T[2][4]<=1, "%.1f"%T[2][4])
must_fail("'.7545' with a detector on half of the face and the resistance of the full face", khalf(B)*f.R>=C1, "%.3f"%(khalf(B)*f.R))
B=slab([(.5,1,1,0),(.5,1,.05,0)],100); must_fail("'.7545' with the heat capacity of the rear layer instead of the mean", F.UNIF*.05/B.half()*B.R>=C1, "%.3f"%(F.UNIF*.05/B.half()*B.R))
ok("memory", guard()<280, "peak %.0f MB"%guard()); print("RESULT:", "ALL CHECKS PASSED, ALL CONTROLS FAILED" if not bad else "%d PROBLEMS"%bad); sys.exit(bad>0)
