# Theorem 3 (a) in one dimension (rings of four and six units), the bond lemma (Lemma 3), and the area of closed walks (Theorem 3 (b)).
# On a ring the proof gives F(theta)-F(0) <= 1.3412*2*5^(1/2) V_s q^L = 5.998 V_s q^L; in three dimensions the factor is 3 L^2 times larger.
from five import *
rng=np.random.default_rng(3); n7=unit7()
def ring(N,Vs,A): return [(j,(j+1)%N,tuple(Vs[j]),A[j],0) for j in range(N)]
U=lambda vc,vs:(vs,vs,vs,vc,vc)
S4={T:Sys(n7,4,dead(T)) for T in (0,.1,.4,1.)}; worst=0
for T,S in S4.items():
    for q in (.3,.6,.9):
        f0=S.F(ring(4,[U(q,1)]*4,[0]*4),T)
        for th in (.5,1.5,np.pi):
            d=S.F(ring(4,[U(q,1)]*4,[th/4]*4),T)-f0; worst=max(worst,d/(5.998*q**4) if d>-1e-10 else 1e9)
check("magnet side, ring of 4, T=0,.1,.4,1, q=.3,.6,.9, three twists: 0 <= F(theta)-F(0) <= bound",worst<1,"largest part of the bound %.4f"%worst)
S6=Sys([m[:6,:6] for m in n7],6); r=[]; 
for q in (.5,.8):
    H0=S6.F(ring(6,[U(q,1)]*6,[0]*6),0); d=S6.F(ring(6,[U(q,1)]*6,[np.pi/6]*6),0)-H0; r.append(d/(5.998*q**6)); print("   ring of 6, T=0, q=%.1f: F(pi)-F(0)=%.6f"%(q,d))
check("magnet side, ring of 6, T=0",0<min(r) and max(r)<1,"largest part of the bound %.4f"%max(r))
S=S4[.1]; d=S.F(ring(4,[U(1,.3)]*4,[np.pi/4]*4),.1)-S.F(ring(4,[U(1,.3)]*4,[0]*4),.1)
check("pair side with the ratio of the couplings in the bound: false",d>5.998*.3**4,"%.3f against %.3f"%(d,5.998*.3**4),control=True)
# bond lemma: sum w_b <k_p p_b - k_s s_b>_A >= (mean F_u(v_x) - F(A))/t0, and its uniform form with the constant of Lemma 2 for a ring
def deriv(S,N,r,A,w,kp,ks,T,h=1e-4):
    f=lambda t:S.F(ring(N,[U(1-t*kp*w[j],r+t*ks*w[j]) for j in range(N)],A),T)
    return (f(h)-f(-h))/2/h
low=9;low2=9;ctl=9
for c in range(8):
    T=(.1,.2)[c%2]; S=S4.setdefault(T,Sys(n7,4,dead(T))); r=(.3,.6,.85,.95)[c//2]; A=rng.uniform(-np.pi,np.pi)*np.ones(4)/4*(1 if c%3 else 0)+ (np.pi/4 if c%3==0 else 0)
    wx=rng.uniform(.5,1,4); w=[(wx[j]+wx[(j+1)%4])/2 for j in range(4)]; eta=.5; ks=.15; kp=.35; t0=eta*(1-r)/max(wx)
    FA,F0=S.F(ring(4,[U(1,r)]*4,A),T),S.F(ring(4,[U(1,r)]*4,[0]*4),T)
    vb=[U(1-t0*kp*w[j],r+t0*ks*w[j]) for j in range(4)]; mean=np.mean([S.F(ring(4,[vb[x],vb[x-1]]*2,[0]*4),T) for x in range(4)])
    lhs=deriv(S,4,r,A,w,kp,ks,T); low=min(low,lhs-(mean-FA)/t0)
    u=max(wx); P=(1-eta*(1-r)*kp-T*np.log(16))/(1-eta*(1-r)*kp+1.5*(r+eta*(1-r)*ks))
    one=deriv(S,4,r,A,[1.]*4,kp,ks,T); t1=eta*(1-r); rhs=4*(kp-1.5*ks)*P; low2=min(low2,one+(FA-F0)/t1-rhs); ctl=min(ctl,one-rhs)
check("bond lemma with weights, 8 cases",low>-1e-5,"smallest difference %.4f"%low)
check("bond lemma, uniform weight, constant of Lemma 2",low2>-1e-5,"smallest difference %.4f"%low2)
check("bond lemma without the excess: false",ctl<0,"%.4f"%ctl,control=True)
worst=0
for t in range(20000):
    k=2*rng.integers(2,12); a=rng.integers(0,k//2+1); st=[(1,0)]*a+[(-1,0)]*a+[(0,1)]*(k//2-a)+[(0,-1)]*(k//2-a); st=np.array(st)[rng.permutation(k)]
    p=np.cumsum(st,0); area=.5*np.sum(np.r_[0,p[:-1,0]]*st[:,1]-np.r_[0,p[:-1,1]]*st[:,0]); worst=max(worst,abs(area)/(k*k/8))
check("closed walks with k steps: area <= k^2/8 (20000 walks)",worst<=1,"largest part %.3f"%worst)
finish()
