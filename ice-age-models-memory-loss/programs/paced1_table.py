# Paced model, preparation for program 1: normalised solstice insolation at 65 N from the table (ball arithmetic, python-flint), cubic pieces with central-difference slopes; per step of 1/M kyr outer bounds
# of the values, the mean and the slope (Bernstein coefficients). Also the constants c0, c1 of the interpolation lemma (Peano kernel, sums with an error bound).
# usage: paced1_table.py TABLE.gz OUT KM M
import sys, numpy as np, gzip
from flint import arb, ctx, fmpq
ctx.prec=120
def lemma(S=1500,U=60000):   # f with third derivative f3, |f3| <= K, p = f - interpolant on [0,1], nodes -1,0,1,2: p(s) = int k(s,u) f3(u) du, k = ((s-u)_+^2 - sum w_i(s) (i-u)_+^2)/2
    u=-1+3*(np.arange(U)+.5)/U; du=3/U; pl=lambda x:np.maximum(x,0); q=[pl(i-u)**2/2 for i in range(-1,3)]; b0=b1=0
    for s in (np.arange(S)+.5)/S:
        w=[(-s+2*s*s-s**3)/2,(2-5*s*s+3*s**3)/2,(s+4*s*s-3*s**3)/2,(-s*s+s**3)/2]; v=[(-1+4*s-3*s*s)/2,(-10*s+9*s*s)/2,(1+8*s-9*s*s)/2,(-2*s+3*s*s)/2]
        b0=max(b0,abs(pl(s-u)**2/2-sum(a*x for a,x in zip(w,q))).sum()*du); b1=max(b1,abs(pl(s-u)-sum(a*x for a,x in zip(v,q))).sum()*du)
    # errors: the kernels change with u at most at the rate 12 (3 cells of length 1, midpoint sums), with s over half a cell the first integral at most at the rate c1, the second at most at the rate 2.5
    return b0+3*12*du/4+.5/S*.17+1e-9, b1+3*12*du/4+.5/S*2.5+1e-9
c0,c1=lemma(); print('interpolation lemma: c0 <= %.5f, c1 <= %.5f'%(c0,c1)); assert c0<=.048 and c1<=.168
src,out,KM,M,NN=sys.argv[1],sys.argv[2],int(sys.argv[3]),int(sys.argv[4]),2600   # mean and standard deviation over the ages 0..NN
rows=[l.replace('D','E').split() for l in gzip.open(src,'rt').read().splitlines()[:max(KM+4,NN+1)]]
phi=arb.pi()*65/180; sp,cp,tp=phi.sin(),phi.cos(),phi.tan()
W=[]
for k,r in enumerate(rows):
    assert abs(float(r[0])+k)<1e-9
    e,eps,w=arb(r[1]),arb(r[2]),arb(r[3]); s=eps.sin(); H=(-tp*eps.tan()).acos()
    W.append(((1+e*(arb.pi()*3/2-w).cos())/(1-e*e))**2*(H*sp*s+(cp*cp-s*s).sqrt()))
mu=sum(W[:NN+1],arb(0))/(NN+1); sd=(sum(((x-mu)**2 for x in W[:NN+1]),arb(0))/(NN+1)).sqrt()
I=[(x-mu)/sd for x in W]; assert max(float(x.rad()) for x in I)<1e-25
print('today',W[0].str(12),'mean, standard deviation for S0 = 1365 W/m2',float(mu)*1365/np.pi,float(sd)*1365/np.pi,'max I',max(float(x) for x in I[:KM+1]),'min',min(float(x) for x in I[:KM+1]))
y=np.array([float(x) for x in I]); np.save(out+'_nodes.npy',y)     # each float within 1e-15 of the ball
# time runs forward: interval from age k+1 to age k ; k=KM-1..0 ; tangents by central differences; at k=0 one-sided (y0-y1)
def node(k): return y[k] if k>=0 else 3*y[0]-3*y[1]+y[2]
res=[]
B=np.zeros((KM*M,6)); n=0
for k in range(KM-1,-1,-1):
    a,b=node(k+1),node(k); da=(node(k)-node(k+2))/2; db=(node(k-1)-node(k+1))/2
    c0,c1,c2,c3=a,da,3*(b-a)-2*da-db,2*(a-b)+da+db
    j=np.arange(M)/M; h=1./M
    q0=c0+j*(c1+j*(c2+j*c3)); q1=h*(c1+j*(2*c2+3*j*c3)); q2=h*h*(c2+3*j*c3); q3=h**3*c3
    b0,b1,b2,b3=q0,q0+q1/3,q0+2*q1/3+q2/3,q0+q1+q2+q3
    lo=np.minimum(np.minimum(b0,b1),np.minimum(b2,b3)); hi=np.maximum(np.maximum(b0,b1),np.maximum(b2,b3)); m=(b0+b1+b2+b3)/4
    d0,d1,d2=3*(b1-b0)*M,3*(b2-b1)*M,3*(b3-b2)*M
    B[n:n+M]=np.stack([lo-1e-12,hi+1e-12,m-1e-12,m+1e-12,np.minimum(np.minimum(d0,d1),d2)-1e-9,np.maximum(np.maximum(d0,d1),d2)+1e-9],1); n+=M
B.tofile(out+'.bin'); t=np.array([float(x) for x in I[:KM+4]]); print('largest third difference of the table, ages 0 to %d: %.5f'%(KM+3,abs(np.diff(t,3)).max())); print('RESULT table for program 1: steps',n)
