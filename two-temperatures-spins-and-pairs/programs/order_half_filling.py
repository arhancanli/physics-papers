"""Lower bound for the order n_0 of hard-core holes at half filling, T > 0, d = 3, for EVERY even L >= 6 (t = 1).
n_0/2 >= e - S_L(e), S_L(e) = V^-1 sum over p != 0 with c_p > 0 of F(c_p), F(c) = c[ sqrt((e+4e^2c)/(1-c))/2 + T/(12(1-c)) ], for the true e >= e0 = 1/8 - T ln2/12.
F increases in c and c_p falls in every |p_j|. So (A) 6 <= L <= L1: the sum itself. (B) points with no zero component: sum <= integral I <= upper Riemann sum (corner next to 0);
points with one or two zero components are added: exactly for L1 < L <= L2, by 1-cos p >= 2p^2/pi^2 for L > L2.
e - S_L(e) is convex in e, and its slope at e0 is > 0 by the same bounds, so e = e0 is the worst case.
Rounding: all sums have terms >= 0, at most 1e8 terms, each with relative error below 1e-14; total below 1e-7, the result is lowered by 1e-6."""
import math, resource, sys
import numpy as np
TS=[float(x) for x in (sys.argv[1].split(',') if len(sys.argv)>1 else '.05,.1,.2,.3,.4,.5,.6'.split(','))]
L1,L2,M=(int(x) for x in sys.argv[2:5]) if len(sys.argv)>4 else (300,1400,600)
e0=[1/8-T*math.log(2)/12 for T in TS]; nT=len(TS)
def terms(a,W):
    """a = 1-c (array), W = weights; returns sum W F for each T, and sum W dF/de for each T"""
    ok=a<1-1e-15; a=a[ok]; W=W[ok]; c=1-a; r=1/a; g=(W*c*r).sum(); q=W*c*np.sqrt(r); out=np.empty(2*nT)
    for i,(T,e) in enumerate(zip(TS,e0)):
        s=np.sqrt(e+4*e*e*c); out[i]=.5*(q*s).sum()+T/12*g; out[nT+i]=.25*(q*(1+8*e*c)/s).sum()
    return out
def cube(h,n,wt):
    """sum over 0 <= k <= j <= i < n of multiplicity x wt(i)wt(j)wt(k) x F at p = h(i,j,k), origin excluded; n points"""
    s2=2/3*np.sin(np.arange(n)*h/2)**2; w=wt(np.arange(n)).astype(float); tot=np.zeros(2*nT); J,K=np.meshgrid(np.arange(n),np.arange(n),indexing='ij'); low=J>=K; J=J[low];K=K[low]; A=s2[J]+s2[K]; WW=w[J]*w[K]; eq=(J==K)
    for i in range(n):
        m=(i+1)*(i+2)//2; a=A[:m]+s2[i]; mu=np.where(J[:m]==i,np.where(eq[:m],1.,3.),np.where(eq[:m],3.,6.))*WW[:m]*w[i]
        if i==0: continue
        tot+=terms(a,mu)
    return tot
def planes(L):
    n=L//2+1; h=2*math.pi/L; s2=2/3*np.sin(np.arange(1,n)*h/2)**2; w=np.full(n-1,2.); w[-1]=1
    tot=3*terms(s2,w)/L**3
    for b in range(0,n-1,64): tot=tot+3*terms(np.add.outer(s2[b:b+64],s2).ravel(),np.outer(w[b:b+64],w).ravel())/L**3
    return tot
worst=np.full(nT,9.); at=[0]*nT; slope=np.full(nT,9.); E=np.array(e0)
def use(S,L):
    global slope
    for i in range(nT):
        v=2*(E[i]-S[i])
        if v<worst[i]: worst[i]=v; at[i]=L
    slope=np.minimum(slope,1-S[nT:])
for L in range(6,L1+1,2): use(cube(2*math.pi/L,L//2+1,lambda k,L=L:np.where((k==0)|(k==L//2),1,2))/L**3,L)
A=worst.copy(); print('L from 6 to',L1,': n_0 >=',' '.join(f'{x:.4f}' for x in A))
h=math.pi/M; I=cube(h,M,lambda k:np.ones(len(k)))/M**3                      # upper sum, cell at the origin separately:
k=6/(1-h*h/12)                                                                # 1-c >= |p|^2/k there; octant of the ball of radius sqrt(3) h
for i,(T,e) in enumerate(zip(TS,e0)):
    s=e+4*e*e; I[i]+=(.5*math.sqrt(s*k)*(math.pi/2)*1.5*h*h+T/12*k*(math.pi/2)*math.sqrt(3)*h)/math.pi**3; I[nT+i]+=.25*(1+8*e)/math.sqrt(e)*math.sqrt(k)*(math.pi/2)*1.5*h*h/math.pi**3
for L in range(L1+2,L2+1,2): use(I+planes(L),L)
B=worst.copy(); print('L up to',L2,': n_0 >=',' '.join(f'{x:.4f}' for x in B))
# L > L2: 1-c >= 2|p|^2/(3 pi^2); with p = 2 pi n/L: sum over n in quarter plane, 1 <= n1,n2 <= L/2, of 1/|n| <= pi R/2, of 1/|n|^2 <= 1/2+ (pi/2) ln R + pi/2, R = L/sqrt2
L=L2; R=L/math.sqrt(2); a=3*math.pi**2/2; S=I.copy()                          # every term below falls in L
for i,(T,e) in enumerate(zip(TS,e0)):
    s=e+4*e*e
    for off,co,ct in ((0,.5*math.sqrt(s*a),T/12*a),(nT,.25*(1+8*e)/math.sqrt(e)*math.sqrt(a),0)):
        S[off+i]+=3/L*4*(co*math.pi*R/2/(2*math.pi*L)+ct*(.5+math.pi/2*math.log(R)+math.pi/2)/(2*math.pi)**2)+3/L**2*2*(co*(1+math.log(L/2))/(2*math.pi)+ct*L/(2*math.pi)**2*math.pi**2/6)
use(S,'>'+str(L2)); ok=True
print('integral (upper bound), n_0 in the limit >=',' '.join(f'{2*(e-x):.4f}' for e,x in zip(e0,I)))
for i,T in enumerate(TS):
    n0=worst[i]-1e-6; ok&=slope[i]>0; print(f'T = {T} t: n_0 >= {math.floor(n0*1e4)/1e4:.4f} for every even L >= 6 (worst L: {at[i]}), smallest slope in e {slope[i]:.3f}; n_0^2/44 = {max(n0,0)**2/44:.2e}')
# control: two dimensions. There E_p = 4(1-c_p), e0 = 1/8 - T ln2/8, and the sum grows like T ln L: no order may come out for large L
def square(T,L):
    e=1/8-T*math.log(2)/8; n=L//2+1; s2=np.sin(np.arange(n)*math.pi/L)**2; w=np.full(n,2.); w[0]=w[-1]=1; S=0.
    for b in range(0,n,64):
        a=np.add.outer(s2[b:b+64],s2); W=np.outer(w[b:b+64],w); m=(a<1)&(a>0); c=1-a[m]; S+=(W[m]*c*(.5*np.sqrt((e+4*e*e*c)/a[m])+T/(8*a[m]))).sum()
    return 2*(e-S/L/L)
for T in (.1,.2):
    v=[square(T,L) for L in (8,64,512,4096)]; neg=v[-1]<0 or v[-1]<v[-2]-.5*T/math.pi/4*math.log(8); ok&=neg
    print(f'control, two dimensions, T = {T} t, L = 8, 64, 512, 4096: bound',' '.join(f'{x:.4f}' for x in v),'| falls without limit (about T ln L / (2 pi))' if neg else '| FAIL: does not fall')
print('ok' if ok else 'FAIL',' peak MB',resource.getrusage(resource.RUSAGE_SELF).ru_maxrss>>20); sys.exit(not ok)
