# Program B, step 1 (ball arithmetic, python-flint): equilibrium, threshold a_c(N) and the neighbourhood of the line.  usage: python localB.py N OUTFILE
# Writes for covB.cpp: an upper bound of E*, a lower bound of a_c, the equilibrium gaps with error, the radius r0 of the ball that is settled here.
import sys, math
from flint import arb, arb_mat, acb_mat, ctx
ctx.prec=180
N=int(sys.argv[1]); n=N-1; one=arb(1)
x=[arb((i-(N-1)/2)*1.0) for i in range(N)]
def grad(x): return [x[i]-sum(((one if i>j else -one)/(x[i]-x[j])**2 for j in range(N) if j!=i),arb(0)) for i in range(N)]
def hess(x):
    H=arb_mat(N,N)
    for i in range(N):
        H[i,i]=1+sum((2/abs(x[i]-x[j])**3 for j in range(N) if j!=i),arb(0))
        for j in range(N):
            if j!=i: H[i,j]=-2/abs(x[i]-x[j])**3
    return H
for it in range(200):
    g=arb_mat(N,1,[-z for z in grad(x)]); s=hess(x).solve(g); t=1.0
    while any(float((x[i+1]+s[i+1,0]*t-x[i]-s[i,0]*t).mid())<=0.3*float((x[i+1]-x[i]).mid()) for i in range(n)): t/=2
    x=[(x[i]+s[i,0]*t).mid() for i in range(N)]
    if t==1 and max(abs(float(s[i,0])) for i in range(N))<1e-45: break
rad=sum((abs(z) for z in grad(x)),arb(0))                            # |x*-x|<=|grad A(x)|, because Hess A >= 1
X=[z+arb(0,float(rad.upper())*1.001) for z in x]
D=lambda i,j: abs(X[i]-X[j])
E=sum((z*z for z in x),arb(0))/2+sum((1/abs(x[i]-x[j]) for i in range(N) for j in range(i)),arb(0))   # A(x)>=E*
L=acb_mat(N,N)
for i in range(N):
    for j in range(N):
        if i!=j: L[i,j]=-1/D(i,j)**3; L[i,i]+=1/D(i,j)**3
ev,R=L.eig(right=True); order=sorted(range(N),key=lambda k:-float(ev[k].real.mid())); ac=ev[order[0]].real; l2=ev[order[1]].real; gap=ac-l2   # rigorous simple eigenvalues
assert all(bool(ev[order[k]].real>ev[order[k+1]].real) for k in range(N-1))
v=[R[i,order[0]].real for i in range(N)]; nv=sum((z*z for z in v),arb(0)).sqrt(); v=[z/nv for z in v]
P=[(i,j) for i in range(N) for j in range(i+1,N)]; vv={p:(v[p[0]]-v[p[1]])*(v[p[0]]-v[p[1]]) for p in P}; d={p:D(*p) for p in P}
K4=sum((vv[p]*vv[p]/d[p]**5 for p in P),arb(0)); f=[sum((vv[p]/d[p]**4 for p in P if p[0]<=k<p[1]),arb(0)) for k in range(n)]; fa=sum((z*z for z in f),arb(0)).sqrt()
def ball(r,C):
    """Lemma: for 0<|b|<=r (b = deviation of the gaps) the weights w=(d^2+tau v_ij^2)^(-3/2), tau=(2/K4)(f.b)^- + C|b|^2, satisfy L_w<=a_c and W_w>E*."""
    r=arb(r); C=arb(C); tau=2*fa*r/K4+C*r*r; Q=arb(0); row=[arb(0)]*N; deg=[arb(0)]*N; K4b=arb(0); M=arb_mat(n,n)
    for p in P:
        i,j=p; e=arb(j-i).sqrt()*r/d[p]; y=2*e+e*e+tau*vv[p]/d[p]**2
        if not (y<0.6 and e<0.5): return False
        c=arb(15)/8/(1-y)**3/(1-y).sqrt(); Q+=vv[p]*c*y*y/d[p]**3; dw=(arb(3)/2*y+c*y*y)/d[p]**3
        for a in p: row[a]+=dw*abs(v[i]-v[j]); deg[a]+=dw
        K4b+=vv[p]*vv[p]/(d[p]*(1-e))**5; h=1/(d[p]**3*(1+e))+one/(2*N)
        for a in range(i,j):
            for b in range(i,j): M[a,b]+=h
    norm=2*max(deg,key=lambda z:float(z.upper()));
    if not norm<gap: return False
    if not Q+sum((z*z for z in row),arb(0))/(gap-norm)<=arb(3)/2*K4*C*r*r: return False
    cub=arb(3)/8*K4b*(4*fa*C*r/K4+C*C*r*r)
    for a in range(n):
        for b in range(n): M[a,b]-=arb(3)/2*K4b/K4**2*f[a]*f[b]
        M[a,a]-=cub
    for k in range(n):       # elimination in ball arithmetic: all pivots positive, so M is positive definite for every value in the balls
        if not M[k,k]>0: return False
        for i in range(k+1,n):
            q=M[i,k]/M[k,k]
            for j in range(k+1,n): M[i,j]-=q*M[k,j]
    return True
best=None
for r in [x*1e-4 for x in (30,25,20,18,16,14,12,11,10,9,8,7,6.5,6,5.5,5,4.5,4,3.5,3,2.5,2,1.5,1)]:
    for C in [10*1.12**k for k in range(45)]:
        if ball(r,C): best=(r,C); break
    if best: break
assert best
def dn(z): q=float(z.lower().mid()); return math.nextafter(q,-math.inf)
def up(z): q=float(z.upper().mid()); return math.nextafter(q,math.inf)
T=[x[i+1]-x[i] for i in range(n)]; r0=best[0]
# quartic coefficient of the transition (Theorem on the transition)
H=hess(X); 
w1=[sum((vv[(min(i,j),max(i,j))]/D(i,j)**4*(1 if i>j else -1) for j in range(N) if j!=i),arb(0)) for i in range(N)]   # gradient of sum v_ij^2 delta_ij/D^4 in x
sol=H.solve(arb_mat(N,1,w1)); bN=arb(3)/8*K4-arb(9)/8*sum((w1[i]*sol[i,0] for i in range(N)),arb(0))
S=math.ceil(float((2*E*N/(N-1)).sqrt().upper())*16+.001)/16
print('N=%d E*=%s a_c=%s second=%s b_N=%s |x*-x|<=%.1e'%(N,E.str(15,radius=False),ac.str(20),l2.str(8,radius=False),bN.str(8),float(rad.upper())))
print('alternating signs of v:',all(bool(v[i]*v[i+1]<0) for i in range(n)),' ball r0=%g C=%.2f positive definite'%best,' range of gaps [0,%g]'%S)
with open(sys.argv[2],'w') as o:
    o.write('%d %s %s %s %s %s\n'%(N,up(E).hex(),dn(ac).hex(),float(r0).hex(),float(S).hex(),(1e-15).hex()))
    for z in T: o.write(float(z).hex()+'\n')
print('RESULT localB N=%d %s'%(N,'PASS' if bool(bN>0) else 'FAIL'))
