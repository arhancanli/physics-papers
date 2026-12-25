# constants_1.py: the numerical conditions of Section 8.6 of the paper (very large parameters), in interval arithmetic (mpmath.iv, 80 bits, outward rounding).
# Only the point r = 2, k = kappa = K0 is needed (Lemma 8.2); everything is kept as a logarithm to base 2.
# usage: python3 -I constants_1.py            the five parameter sets of the paper
#        python3 -I constants_1.py control    parameter sets that must be refused
import sys
from mpmath import iv
iv.prec = 80
I = iv.mpf
def lg(x): return iv.log(x)/iv.log(I(2))
def lo(x): return float(x.a)
def hi(x): return float(x.b)

def conditions(model, size, zstar, B, K0):
    """model 'S': spin S = M/2 at each site, size = M. model 'R': cells of n^3 sites, size = n, every range R >= 2n-1."""
    g = I(1)/6; zs = I(zstar); B = I(B); k = I(K0); r = I(2)
    if model == 'S':
        M = I(size); zmax = 6*M; p = 8; tt = B/M
    else:
        n = I(size); M = n**3; zmax = (4*n+1)**3-1; zmin = (4*n-1)**3-1; p = 4
        tt = 512*(M/zmin)*(B/M)/I(4)**(I(5)/4)                    # bound for the mean of <Y_0 Y_y> over the partners y
    dl = iv.sqrt(3*tt/2)                                          # |zeta - zeta_min| <= dl
    m2 = 1-(zs+dl)**2-3*tt                                        # lower bound for m^2
    if lo(m2) <= 0: return False, {}
    gm = g*iv.sqrt(m2)
    X = I(4)/9*m2*M/(4*iv.sqrt(I(2))*(1+B))                       # insertion fails with probability <= exp(-X r^(5/4))
    e = 1+dl+zs/(100*iv.sqrt(1-zs**2))+2*tt+I(1)/100              # energy of Y_b psi <= 2 e z/|b|
    E1 = iv.sqrt(2*e*zmax/M)
    cn = 1/iv.sqrt(I(8))+iv.sqrt(I(7)/16)/(1-1/iv.sqrt(I(2)))
    aw = iv.sqrt(I(1)/4+(B/2+1)/(M*m2))
    near = I('1.01')*aw*cn/g*E1/B                                 # cells next to each other
    trans = I('1.01')*iv.sqrt(8/M)/gm*I(2)**(-3*k/2)*E1*M/B       # from cell means to stations
    source = I('1.01')*I('0.001')/iv.sqrt(gm)*E1/B                # source, boxes of at least 10^4 M cells in each direction
    D = I('4.02')*zmax
    lv = lambda kk: lg(8*D*(3*kk)**2)                             # price of one exchange
    amp = lambda rr, kk: -2*lg(gm)+2*p*rr*lv(kk)
    Theta = lambda rr, kk: 2*lg(p*rr)+amp(rr, kk)+6*lg(rr)+2*lg(M)
    WF = lg(I('2.02')*E1*M/B); W = lg(130*M/B); ln2 = iv.log(I(2))
    f1 = WF+(lg(6*r)+Theta(r, k)-k)/2
    f2 = WF+(3*lg(r)+Theta(2*r, k+1)-3*k)/2
    g1 = W+5*k/4+1+amp(r, k)+3*(k+1)-X/ln2
    g2 = W+5*k/4+1+amp(r, k)+3*(k+1)+3+3*lg(r)+2*lg(M)+lg(p*r)+amp(r, k)+lg(32*D**2)+4*lg(3*k)-6*k
    c = 4*p*r/(k*ln2)                                             # d/dk of 2 p r log2 v_k; for f2 it is twice as large
    slopes = [(-1+c)/2, (-3+2*c)/2, I(17)/4+c-X/(k*ln2), I(17)/4-6+2*c+4/(k*ln2)]
    main = near+trans+source
    top = max(hi(x) for x in (f1, f2, g1, g2)); sl = max(hi(x) for x in slopes)
    start = iv.sqrt(I(301))/B
    ok = hi(main) < 0.999 and top < -40 and sl < -0.4 and hi(start) < 1 and lo(lv(k)) > 14 and hi(-lg(gm)) > 0
    return ok, dict(M=hi(M), z=hi(zmax), m2_lower=lo(m2), three_t=hi(3*tt), dl=hi(dl), X_over_K0=lo(X/k), near=hi(near), main=hi(main), f1=hi(f1), f2=hi(f2), g1=hi(g1), g2=hi(g2), slope=sl, start=hi(start))

SETS = [('S', 3300000, '0', 28, 2600), ('S', 4600000, '0.5', 28, 2600), ('S', 18500000, '0.9', 28, 2600),
        ('R', 500, '0.96', 95, 1500), ('R', 210, '0.5', 95, 1600)]
CONTROL = [('S', 2600000, '0', 28, 2600), ('S', 18500000, '0.96', 28, 2600), ('S', 3300000, '0', 27, 2600), ('R', 170, '0', 95, 1600), ('R', 210, '0.9', 95, 1600)]
if __name__ == '__main__':
    control = len(sys.argv) > 1 and sys.argv[1] == 'control'
    res = []
    for s in (CONTROL if control else SETS):
        ok, d = conditions(*s); res.append(ok)
        print(s, 'HOLDS' if ok else 'REFUSED')
        if d: print('   '+'  '.join('%s=%.6g' % kv for kv in d.items()))
    if control: print('RESULT CONTROLS REFUSED' if not any(res) else 'RESULT CONTROL ACCEPTED (BAD)')
    else: print('RESULT PASS' if all(res) else 'RESULT FAIL')
