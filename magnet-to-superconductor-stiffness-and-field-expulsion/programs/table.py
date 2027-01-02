# Numbers of the paper. Table of m(T,r) in interval arithmetic from the certified upper bounds of I_1, I_2, I_3 (earlier paper, magnet-to-superconductor-by-one-coupling);
# the same integrals by a midpoint sum (floating point) as a check; the functions of Lemma 6; the constants of Theorem 3.
from five import check,finish,np
from mpmath import iv,mp,mpf
mp.dps=30; iv.dps=30; I1,I2,I3=iv.mpf("0.16361"),iv.mpf("0.29305"),iv.mpf("0.25771")
def low(T,r,i1=I1,i2=I2,i3=I3):
    T,r=iv.mpf(T),iv.mpf(r); tau=1-T/3*iv.log(16); y=2+3*r
    return tau/y-iv.sqrt(i1*(3*(1-1/y)*tau*i1+(1+r/4)*i2))/2-T/2*i3
RS=["0","0.2","0.4","0.6","0.8","1"]; tab={}
print("lower constant m(T,r), lower end of the interval, rounded down to four places")
for T in ("0","0.03","0.06","0.087"):
    row=[int(mp.floor(mpf(low(T,r).a)*10000)) for r in RS]; tab[T]=row; print("  T=%s  "%T+"  ".join(".%04d"%v for v in row))
check("table of the paper",tab=={"0":[3515,2266,1482,941,543,238],"0.03":[3348,2132,1368,841,454,156],"0.06":[3180,1998,1255,742,365,75],"0.087":[3029,1877,1152,652,285,2]})
check("m > 0 for T = .087, r in steps of .01",min(mpf(low("0.087",str(k/100)).a) for k in range(101))>0)
check("T = .1, r = 1: nothing is proved",mpf(low("0.1","1").b)<0,"%.4f"%float(mpf(low("0.1","1").b)),control=True)
print("  upper over lower constant at T=0: "+"  ".join("%.1f"%(.5401/(v/1e4)) for v in tab["0"]))
def grid(n):
    c=np.cos((np.arange(n)+.5)*np.pi/n); a=c[:,None]+c[None,:]; out=np.zeros(3); m2={}
    for z in c:
        S=a+z; E=3-S; p=np.maximum(S/3,0); out+=[(p/E**.5).sum(),(S*p/E**.5).sum(),(p/E).sum()]
        for r in (0.,.5,1.):
            for T in (0.,.087):
                P=2*(1-T/3*np.log(16))/(2+3*r); x=S/3; cc=6*(1+3*r)*P+(12+3*r)*x
                m2[r,T]=m2.get((r,T),0)+(p*np.sqrt(np.maximum(cc,0)/E)).sum()
    return out/n**3,{k:v/n**3 for k,v in m2.items()}
a,ma=grid(120); b,mb=grid(240); est=2*b-a   # the singular cell at q = 0 costs O(1/n) in I_3
check("integrals below the certified bounds",est[0]<.16361 and est[1]<.29305 and est[2]<.25771,"%.5f %.5f %.5f"%tuple(est))
for r in (0.,.5,1.):
    for T in (0.,.087):
        P=2*(1-T/3*np.log(16))/(2+3*r); m=.5*(P-.5*(2*mb[r,T]-ma[r,T])-T*est[2]); lo=float(mpf(low(str(T),str(r)).a))
        check("formula (3) is not below its table value, r=%.1f T=%.3f"%(r,T),m>=lo-1e-6,"%.4f >= %.4f"%(m,lo))
# Lemma 6: pi_1 + u^2 pi_2 >= x (u/2) coth(u/2T_1), and the sum of the means is P - 2m
worst=9; tp=1e-3
for r in (0,.5,1.):
    for T1 in (.01,.1,.2):
        P=2*(1-T1/3*np.log(16))/(2+3*r)
        for x in np.linspace(-1,1,201):
            xp=max(x,0); om=((3*(1-x)+tp)*(6*(1+3*r)*P+(12+3*r)*xp))**-.5; u=np.geomspace(1e-3,300,400)
            worst=min(worst,(xp*(1/(4*om)+T1)+u*u*xp*om/4-x*u/2/np.tanh(u/2/T1)).min())
check("Lemma 6: the two functions dominate",worst>-1e-9,"%.1e"%worst)
k=[iv.mpf("0.16361")/4*iv.sqrt(6*(1+3*iv.mpf(r))*(2+3*iv.mpf(r))/(2*iv.mpf("0.8"))) for r in RS]; check("6 k_0 (1+3r) < .36",max(mpf(v.b) for v in k)<.36,"%.4f"%float(max(mpf(v.b) for v in k)))
c=iv.mpf(5)/4*iv.log(5)*2/3; check("(5/4)(ln 5)(2/3) < 1.3412",mpf(c.b)<mpf("1.3412"),mp.nstr(mpf(c.b),7))
t=iv.mpf("1.3412")*6*iv.sqrt(5); check("1.3412*6*5^(1/2) < 18",mpf(t.b)<18,mp.nstr(mpf(t.b),6))
h=iv.mpf("1.3412")*3*iv.sqrt(5)*(3/iv.exp(1))**3/128; check("factor of the uniform field < .095",mpf(h.b)<mpf("0.095"),mp.nstr(mpf(h.b),6))
s=(1-iv.sqrt(1-iv.mpf(4)*9/60))/2; check("share of units in the state s > .18",mpf(s.a)>mpf("0.18"),mp.nstr(mpf(s.a),5))
finish()
