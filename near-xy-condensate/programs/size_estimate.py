"""A rough count for Section 11.2: how large must the starting side l_2 = 2^k be?  An estimate, NOT part of the proof.
Condition: the loss factors in (6.13) must leave room between l^(-3/2) and the hypothesis r^(-11/10), that is 2.5 log2(Theta_k) <= 0.4 k,
and the failure probability of the insertion must beat the number 2^(3k) of cubes.  Two versions:
  expected: t(r) = r^(-2) and m = 0.95 are put in by hand (this is what spin-wave theory suggests);
  as written: the hypothesis t(r) <= r^(-11/10), r_k^(11/10) = 5000 k/kappa^2 and the kappa of the proof, for a given smallest density."""
from math import log2, log, sqrt
def smallest(log2theta):                     # smallest x = log10(k) with 2.5 log2(Theta_k) <= 0.4 k
    lo, hi = 1., 400.
    for _ in range(200):
        x = (lo+hi)/2
        if 2.5*log2theta(x) <= .4*10**x: hi = x
        else: lo = x
    return hi
L10 = log2(10)
def expected(steps):                         # steps*r exchanges for a link; insertion exponent (1/16-sqrt2/64) m^2 r^2 >= 3 k ln 2; n = 2k
    A = sqrt(3*log(2)/((1/16-sqrt(2)/64)*.95**2)); return lambda x: 4+steps*A*10**(x/2)*(log2(384*4)+2*x*L10)
def written(rho1):
    s = rho1*(1-rho1)/400; kap2 = s          # Proposition 7.6: 2s = rho1(1-rho1)/200
    return lambda x: log2(8/sqrt(kap2))+12*2*(5000/kap2)**(10/11)*10**(10*x/11)*(log2(384e4)+2*x*L10)
for st in (12, 36): x = smallest(expected(st)); print('expected decay, %d r exchanges for a link: k about 10^%.1f, D_1 about 2^(-4k), below 2^(-10^%.1f)' % (st, x, x+log2(4)/L10))
for r in (.25, .01): x = smallest(written(r)); print('as written, smallest density 2 rho_1 = %.2f: k about 10^%.0f' % (2*r, x))
print('RESULT DONE')
