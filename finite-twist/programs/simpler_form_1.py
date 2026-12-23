# simpler_form_1.py: the simpler form of Section 10.7 of the paper, with eps>=1/2-(T/3)ln2 and D=max(3 eps+(4-6 eps)C, 3/100): other measure (exact integration over q3, monotone sums over
# a (q1,q2) mesh), other formulas, double precision with an outward allowance of 1e-9. Part 2 covers ALL T in (0,1.45] by small intervals.
import numpy as np
n=900; th=np.pi*np.arange(n+1)/n; s=2-2*np.cos(th); i,j=np.triu_indices(n); mult=np.where(i==j,1.,2.)/n**2
F1=lambda x: np.arccos(np.clip(1-x/2,-1,1))/np.pi     # share of q3 in [0,pi] with 2-2cos q3 <= x
low=s[i]+s[j]; high=s[i+1]+s[j+1]; ball=1/(6*np.pi**2)
def bounds(l):   # N- , N+ at the points l
    a=np.empty(len(l)); b=np.empty(len(l))
    for m,x in enumerate(l):
        if x<.08: a[m]=ball*x**1.5; b[m]=ball*(x/(1-x/8))**1.5      # |q|^2>=E; E>=r^2-r^4/12, so r^2<=x/(1-x/8) for x<=.08
        elif x>=12: a[m]=b[m]=1.
        else: b[m]=min((mult*F1(x-low)*(x>low)).sum(),1.); a[m]=max((mult*F1(x-high)*(x>high)).sum(),ball*x**1.5 if x<9.8 else 0)
    return a-1e-10,b+1e-10
def upper(c,a,b): d=np.empty(len(c)+1); d[0]=-c[0]; d[-1]=c[-1]; d[1:-1]=c[:-1]-c[1:]; return np.where(d>0,d*b,d*a).sum()+1e-9
grid=np.unique(np.concatenate([np.geomspace(2e-5,12,1100),[6.,1/.12,10.]])); NA,NB=bounds(grid)
def second(Ta,Tb,b,cells=240):
    # all T in [Ta,Tb], all eps in [1/2-(Tb/3)ln2, e*]; D=max(3 eps+(4-6 eps)(1-E/6), 3/100). n<=F(1/E,2D) increases with T; its slope in the second argument, F_c=q(x)/(4 sqrt(y)), y=2DE, x=sqrt(y)/2T,
    # q(x)=coth x-x/sinh^2 x increasing, decreases with T and with D E. Condition on the sign: lower bound of int (1-bE)^+ F_c C, with F_c at Tb where C>0 and at Ta where C<0.
    A,Z=grid[:-1],grid[1:]; ep=np.linspace(max(.5-Tb*np.log(2)/3-1e-12,0),np.sqrt(12)/6+1e-12,cells+1); res=9; kap=9
    def slope(E,D,T): r=np.sqrt(2*D*E); x=np.minimum(r/(2*max(T,1e-9)),300.); return (1/np.tanh(x)-x/np.sinh(x)**2)/(4*r)
    for x,y in zip(ep[:-1],ep[1:]):
        val=[3*q+(4-6*q)*(1-E/6) for q in (x,y) for E in (A,Z)]; D=np.maximum(np.max(val,axis=0),.03); Dl=np.maximum(np.min(val,axis=0),.03)
        c=np.maximum(1-b*A,0)*.5*np.sqrt(2*D/A)/np.tanh(np.sqrt(2*D*A)/(2*Tb)); L=upper(c*(1+1e-12),NA,NB)
        head=1.001*ball*(3*Tb*np.sqrt(grid[0])+np.sqrt(D[0]/2)*1.5*grid[0]); res=min(res,.5-3*b*(1-x)-L-head)
        if x<4/9:   # for eps>=4/9 condition on the sign holds by (6.4)
            C1=np.maximum(1-b*Z,0)*slope(Z,D,Tb)*(1-Z/6); C2=np.maximum(1-b*A,0)*slope(A,Dl,Ta)*(Z/6-1); kap=min(kap,-upper(np.where(A<6,-np.maximum(C1,0),np.maximum(C2,0)),NA,NB))
    return res,kap
for T,b in ((.1,.12),(.2,.12),(.3,.1),(.5,.06),(.7,.06),(1.,.06),(1.2,.06),(1.3,.06),(1.4,.05),(1.45,.05)):
    c,k=second(T,T,b); print('T=%.2f beta=%g : c(T) >= %.5f   (sign condition: %s)'%(T,b,c,'holds by (6.4)' if k==9 else 'integral >= %.4f'%k),flush=True); assert k>0
edges=np.concatenate([np.linspace(0,.24,7),np.linspace(.24,1.45,1+int(__import__('sys').argv[1]) if len(__import__('sys').argv)>1 else 243)]); edges=np.unique(edges); w=9; km=9
for Ta,Tb in zip(edges[:-1],edges[1:]):
    b=.12 if Tb<=.25 else .1 if Tb<=.4 else .06 if Tb<=1.35 else .05; c,k=second(Ta,Tb,b,24 if Tb<1.3 else 90); w=min(w,c); km=min(km,k)
    if not (c>.004 and k>0): print('NOT COVERED',Ta,Tb,c,k); raise SystemExit(1)
print('all T in (0,1.45], %d intervals: c(T) >= %.5f, condition on the sign: integral >= %.5f'%(len(edges)-1,w,km)); print('RESULT simpler_form_1 done')
