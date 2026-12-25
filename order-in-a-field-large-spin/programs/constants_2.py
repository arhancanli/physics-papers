# constants_2.py: condition (C1) of Section 8.5 and (301)^(1/2) < B (called C2 here), written separately: ball arithmetic (python-flint, arb, 100 bits),
# every scale k = K0, K0+1, ... is summed one by one with the full formulas of Section 8, without the reduction of Lemma 8.2.
# usage: python3 -I constants_2.py [control]
import sys
from flint import arb, ctx
ctx.prec = 100
two = arb(2); LOG2 = two.log()
def L(x): return arb(x).log()/LOG2
def P2(x): return (arb(x)*LOG2).exp()
def q(a, b): return arb(a)/arb(b)
def upper(x): return float(x.mid())+float(x.rad())*1.0000001+1e-300

def run(model, size, znum, zden, B, K0):
    gam = q(1, 6); th = q(znum, zden)
    if model == 'S': M = arb(size); z = 6*M; hop = 8; mean_nb = arb(B)/M
    else:
        M = arb(size)**3; z = (4*arb(size)+1)**3-1; hop = 4
        # each partner y of 0 lies with 0 in at least (2n)^3 translates of a cube of side 4n
        mean_nb = (4*arb(size))**6*(arb(B)/(M*P2(q(5, 2))))/((2*arb(size))**3*((4*arb(size)-1)**3-1))
    shift = (q(3, 2)*mean_nb).sqrt(); msq = 1-(th+shift)**2-3*mean_nb
    if not msq > 0: return False, 'no order parameter'
    m = msq.sqrt(); gm = gam*m; lgm = L(gm)
    en = 1+shift+th/(100*(1-th*th).sqrt())+2*mean_nb+q(1, 100)
    amp_v = (2*en*z/M).sqrt()                               # E(v)^(1/2) <= amp_v l^(-3/2)
    X = (1-2*gam)**2*msq*M/(4*two.sqrt()*(1+B))
    Dst = q(402, 100)*z; lM = L(M)
    # near part for l = 1 : the geometric series over nested cubes summed term by term (200 terms) plus its tail
    ser = 1/arb(8).sqrt()+sum(((q(7, 16)/two**j).sqrt() for j in range(200)), arb(0))+P2(-98)
    near = (q(1, 4)+(q(B, 2)+1)/(M*msq)).sqrt()*ser/(gam*M)
    T0 = arb(8).sqrt()*P2(-q(3*K0, 2))/(gm*M.sqrt())
    S1 = q(1, 1000)/(M*gm.sqrt())
    F = arb(0); T = arb(0)
    radius = []                                              # r_k: smallest power of two with r^5 K0^4 >= k^4
    def r_of(k):
        r = 1
        while r**5*K0**4 < k**4: r *= 2
        return r
    def lTheta(r, k): return 2*L(hop*r)-2*lgm+2*hop*r*L(8*Dst*(3*k)**2)+6*L(r)+2*lM
    kmax = 14*K0; r = 1; rn = r_of(K0)
    expX = {}
    for k in range(K0, kmax+1):
        r = rn; rn = r if (k+1)**4 <= r**5*K0**4 else r_of(k+1)
        lv = L(8*Dst*(3*k)**2); la = -2*lgm+2*hop*r*lv
        lTh = 2*L(hop*r)+la+6*L(r)+2*lM
        F += 2*P2((L(6*r)+lTh-k)/2)
        if rn != r: F += 2*P2((3*L(r)+lTheta(rn, k+1)-3*k)/2)
        if r not in expX: expX[r] = (-X*P2(q(5, 4)*L(r))).exp()
        pe = 5+2*L(Dst)+4*L(3*k)-6*k                         # log2 of the failure probability of one exchange
        Pk = P2(3*(k+1))/arb(r)**3*expX[r]+P2(3+3*(k+1)+3*L(r)+2*lM+L(hop*r)+la+pe)
        Qk = expX[r]+P2(la)*Pk+P2(3*L(r)+lM+L(hop*r)+la+pe)
        T += P2(q(5*k, 4))*(Pk+Qk)
    # beyond kmax: r_k <= 2 (k/K0)^(4/5); each exponent divided by k decreases, so an exponent <= -k/8 at kmax stays <= -k/8
    rb = 2*P2(q(4, 5)*L(q(kmax, K0))); lv = L(8*Dst*(3*kmax+3)**2); la = -2*lgm+2*hop*rb*lv; W = L(202*M/B)
    big = [(L(6*rb)+2*L(hop*rb)+la+6*L(rb)+2*lM-kmax)/2+W+4,
           (3*L(rb)+2*L(2*hop*rb)-2*lgm+4*hop*rb*lv+6*L(2*rb)+2*lM-3*kmax)/2+W+4,
           W+4+q(5*kmax, 4)+3*(kmax+1)+la-X*q(kmax, K0)/LOG2,
           W+4+q(5*kmax, 4)+3*(kmax+1)+6+2*la+3*L(rb)+2*lM+L(hop*rb)+5+2*L(Dst)+4*L(3*kmax)-6*kmax]
    tail_ok = all(x < -q(kmax, 8) for x in big)
    tail = 48*P2(-q(kmax, 8))
    c1 = q(101, 100)*(near+T0+F+tail+S1)*amp_v*M/B+130*(M/B)*T+tail
    c2 = arb(301).sqrt()/B
    # the largest value over l = 2^j is at l = 1: check the l-dependence of the near part directly
    ldep = all(near*P2(-q(j, 2))*P2(q(5*j, 4)-q(3*j, 2)) <= near for j in range(1, 60))
    good = bool(c1 < 1) and bool(c2 < 1) and tail_ok and ldep
    return good, 'C1<=%.6f  C2<=%.4f  log2(F)=%.1f  log2(sum of bad weights)=%.1f  m^2>=%.7f  3t<=%.3g' % (upper(c1), upper(c2), upper(L(F)), upper(L(T)), float(msq.mid())-1e-12, upper(3*mean_nb))

SETS = [('S', 3300000, 0, 1, 28, 2600), ('S', 4600000, 1, 2, 28, 2600), ('S', 18500000, 9, 10, 28, 2600), ('R', 500, 96, 100, 95, 1500), ('R', 210, 1, 2, 95, 1600)]
CONTROL = [('S', 2600000, 0, 1, 28, 2600), ('S', 18500000, 96, 100, 28, 2600), ('S', 3300000, 0, 1, 27, 2600), ('R', 170, 0, 1, 95, 1600), ('R', 210, 9, 10, 95, 1600)]
if __name__ == '__main__':
    control = len(sys.argv) > 1 and sys.argv[1] == 'control'; res = []
    for s in (CONTROL if control else SETS):
        ok, txt = run(*s); res.append(ok); print(s, 'HOLDS' if ok else 'REFUSED', txt)
    if control: print('RESULT CONTROLS REFUSED' if not any(res) else 'RESULT CONTROL ACCEPTED (BAD)')
    else: print('RESULT PASS' if all(res) else 'RESULT FAIL')
