"""Ball arithmetic: a' = eps_2 - eps_4, the second-order shift of the levels |2>, |4> of a square by a weak contact to one end of a dimer
(two sites, hopping 1, the same U).   usage: dimer_ball.py U_num U_den one|all       one: one bond to corner 0;  all: four equal bonds to the four corners.
Uses the opening part of plaquette_ball.py (spectrum and ground vectors of the square)."""
import sys, os
src=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'plaquette_ball.py')).read(); src=src[:src.index('def sylvester')]
kind=sys.argv[3]; sys.argv=sys.argv[:3]; exec(compile(src,'plaquette_ball','exec'))
site=[0] if kind=='one' else [0,1,2,3]
Ed=(U-(U*U+16).sqrt())/2; r=-Ed/2; al=1/(2*(1+r*r)).sqrt(); be=al*r        # v_d(i,j)=al if i!=j, be if i=j
kd0=Ed-2*mu; one=arb(1)
def dimer(up):                                                             # matrix of k_d and vector y for d+_0up (up=0: dimer gains) or d_0up (dimer loses)
    if up==0: return [[U-3*mu-kd0,-one],[-one,U-3*mu-kd0]], [al,be]        # up spins full, down at 0 or 1: v_d(1,j)
    return [[-mu-kd0,-one],[-one,-mu-kd0]], [be,al]                        # no up spin: v_d(0,j)
levels=[Ed-2*mu, arb(0), 2*U-4*mu, -one-mu, one-mu, U-one-3*mu, U+one-3*mu, U-2*mu, -2*mu, (U+(U*U+16).sqrt())/2-2*mu]
assert all(x>levels[0] for x in levels[1:]); dg=min((x-levels[0]).lower() for x in levels[1:])
eps={}
for N in (4,2):
    ka=home[N]; tot=arb(0)
    for up in (0,1):
        k1=(ka[0]+(1 if up else -1),ka[1]); x=None
        for i in site:
            c=cmat(i,0,sec[k1],sec[ka]).T if up else cmat(i,0,sec[ka],sec[k1]); t=A(c)*vec[N]; x=t if x is None else x+t
        Kd,y=dimer(up); Kp=k_ball(k1); n=Kp.nrows(); K=arb_mat(2*n,2*n); b=arb_mat(2*n,1)
        for i in range(n):
            for s in (0,1):
                b[2*i+s,0]=x[i,0]*y[s]
                for q in (0,1): K[2*i+s,2*i+q]+=Kd[s][q]
                for j in range(n): K[2*i+s,2*j+s]+=Kp[i,j]
        z=K.solve(b); tot-=2*tr(b,z)                                       # factor 2: both spins
    eps[N]=tot
ap=eps[2]-eps[4]
print("CERT U=%s/%s dimer %s: gap of the dimer >= %s, eps4=%s eps2=%s a'=%s"%(sys.argv[1],sys.argv[2],kind,S(dg,4),S(eps[4],8),S(eps[2],8),S(ap,8)))
print("RESULT",("a' < 0" if ap<0 else "a' > 0" if ap>0 else "REFUSED: sign undecided"))
