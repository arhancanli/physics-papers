# Where is T = C Omega (Theorems A and B) smaller than the bound of Theorem 2, T^3 = 4 U Omega^2 (39 + log M(T))? Ordinary floating point.
import math
def two_thirds(U,kap,d):                      # solution T/Omega of the bound of Theorem 2, U and kappa in units of Omega
    lo,hi=-5.,60.
    for _ in range(300):
        m=.5*(lo+hi); x=10**m/(4*kap); eta=math.log1p(x); lnM=-d*math.log(math.tanh(eta/4))
        if 3*m*math.log(10)<math.log(4*U*(39+lnM)): lo=m
        else: hi=m
    return 10**hi
def cross(C,k,d):                             # smallest t/Omega with C <= bound of Theorem 2
    lo,hi=-3.,60.
    for _ in range(300):
        m=.5*(lo+hi); kap=2*d*10**m
        if two_thirds(k*kap,kap,d)<C: lo=m
        else: hi=m
    return 10**hi
def size(U,g,dl,C0):                          # largest eps with 4 w C0 + 2 eps <= delta/4, and the size of C that follows (kappa = 1)
    D=g-1; lo,hi=1e-30,D/8
    for _ in range(300):
        e=math.sqrt(lo*hi); G=math.sqrt(e/(2*(D-e))); om=2*G+G*G
        if 4*om*C0+2*e<=dl/4: lo=e
        else: hi=e
    return lo/U, math.sqrt((2*C0/U*math.log(2)+1)/3)*U/lo
TAB={2:[(2.8,1200),(3,330),(3.25,216),(3.5,172),(4,134),(5,100),(6,84),(8,69)],3:[(2.5,1200),(2.75,315),(3,212),(3.5,150),(4,123),(5,97),(6,83),(8,69)]}
for d in TAB:
    for k,C in TAB[d]: print("Theorem A, d=%d, U=%g kappa, C=%d: better than Theorem 2 only for t/Omega > %.3g | Theorem 2 at t/Omega = 10: %.0f Omega, 100: %.0f Omega"%(d,k,C,cross(C,k,d),two_thirds(20*k*d,20*d,d),two_thirds(200*k*d,200*d,d)))
for n,d,k,g,dl in (("square",2,1.75,1.002,.002),("cubic",3,1.5,1.001,.0004)):
    e,C=size(k,g,dl,1.7*k); print("Theorem B, %s lattice, U=%g kappa: eps/U = %.1e, C at least about %.0e in this proof, better than Theorem 2 only for t/Omega > %.0e"%(n,k,e,C,cross(C,k,d)))
for d,C,u,g,e in ((2,330,497.,1.38,.004),(3,212,188.05,1.33,.006)):   # the bound e^2 p^2 w/(1-e(q1+q2)w) of Proposition 3 at u0, U = 3 kappa, kappa = 1
    t2=1/(2*d); tw=math.sqrt(t2); D=g-1; xi=math.sqrt(D*D+t2)-D+2*e*t2/(D-e)**2; b=u/3; th=1/C; J=1.5+g*g/6-math.sqrt(g*g+t2)-xi
    w=4*b*1.001/(1-1.001/(g-e)); q=16*g/3*math.sqrt(u/2/math.pi)*math.exp(-b*J+u*th*th/24)+4*math.sqrt(2)*math.exp(b*(tw+xi)+u*th*th/12-3*(e*math.sqrt(u)/(3*th)-math.sqrt(math.pi/2))**2)
    print("bound of the sum in Theorem A, d=%d, U=3 kappa, u=u0: 10^%.0f"%(d,(2+2*(math.log(8)+b*(tw+xi)+u*th*th/24)+math.log(w)-math.log(1-math.e*q*w))/math.log(10)))
print("size of the order in Proposition 2, sqrt(eps)/2 <= Omega/(2 sqrt(24) T): %.1e at T = 330 Omega, %.1e at T = 212 Omega"%tuple(1/(2*math.sqrt(24)*c) for c in (330,212)))
print("RESULT compare: ended (floating point)")
