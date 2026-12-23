"""Lemma 6.6 and Lemma B.1 in ball arithmetic: the function (6.17), here called G(tau,u), on the window of Theorem 2.2.
The input values are the balls proved by block_b.py; Watson's integral is taken with an error of 1e-8."""
import sys
from flint import arb, ctx
ctx.prec = 120
J0, De, F, cD = arb('1.86890511278 +/- 1e-10'), arb('0.592253152017 +/- 1e-11'), arb('-0.185435786103 +/- 1e-11'), arb('3.270985165 +/- 1e-8')
# integrals by hand, Lemma B.1
g3 = (arb(1) / 6 * arb(5) / 72).sqrt()
first = arb(1) / 12 + g3 / 2
r = arb('1.516386060 +/- 1e-8') - (1 + 1 / arb(6).sqrt()) ** -1 / 2
I, K = (first * r).sqrt(), r - arb(1) / 2
print('I <= %s  K <= %s' % (I.str(8), K.str(8)))
ok = bool(I < arb('0.3991')) and bool(K < arb('0.6614'))
I, K = arb('0.3991'), arb('0.6614')


def rho0(t, u):
    return (arb(1) / 4 - arb(2).log() / 3 * t - u / 3 - De * u / (6 * (1 - De))) / (2 + De)


def cF(t, u):
    return rho0(t, u) - I / 2 * ((1 + De) * rho0(t, u) + u / (6 * (1 - De))).sqrt() - t * K / 6


print('6F = %s' % (6 * F).str(12))
ok &= bool(abs(6 * F + arb('1.1126')) < arb('0.0001'))
u, t = arb('0.0901') / J0, arb('0.05') / J0
print('window: |nu+1.1126 lambda^2| <= 0.09 lambda^2 and T <= 0.05 lambda^2 lie in u <= %s, tau <= %s' % (u.str(7), t.str(7)))
print('G(tau,u) at the corner = %s ; rho_0 at the corner = %s, needed for monotony: > %s' % (cF(t, u).str(7), rho0(t, u).str(7), ((1 + De) * I * I / 16).str(7)))
ok &= bool(cF(t, u) > arb('0.0024')) and bool(rho0(t, u) > (1 + De) * I * I / 16)
print('G(0,0) = %s ; c_D^2 G(0,0) = %s ; divided by 48: %s' % (cF(arb(0), arb(0)).str(7), (cD ** 2 * cF(arb(0), arb(0))).str(7), (cD ** 2 * cF(arb(0), arb(0)) / 48).str(5)))
ok &= bool(cF(arb(0), arb(0)) > arb('0.0182')) and bool(cD ** 2 * cF(arb(0), arb(0)) > arb('0.19'))
for a, b in (('0', '0.077'), ('0', '0.078'), ('0.11', '0'), ('0.12', '0')):
    print('   G(tau=%s, u=%s) = %s' % (a, b, cF(arb(a), arb(b)).str(5)))
print('RESULT constants: verified' if ok else 'FAILED')
sys.exit(0 if ok else 1)
