# The numbers of the table for D = 1: the staggered source h_s/J = lam that is enough for m >= 0.1 in the uniform field h/J = mu/2,
# by the bound with a small source (condition of the theorem, uses J < 0.355 and S0 > 1.1) and by the elementary bound m >= 0.433 - mu^2/(48 lam).
import math
JB, S0, KAP, M0 = 0.355, 1.1, 0.1, 0.433
def holds(mu, lam, q, B, kap=KAP):
    eta = mu/2*(mu/12+math.sqrt(mu*mu/144+lam*kap/3)) + lam*kap; S = S0-2*eta/3; A = 2*B-2*math.sqrt(B*(B-1))
    T = S-A*JB*math.sqrt(6*S)-B*eta*q*q; F = 16+2*lam+mu
    return T > 0 and kap**2+3*q**-3*math.sqrt(kap*F/(2*lam)) < T-1e-9
def best(mu):
    r = (9.0,)
    for q in sorted({2*max(1, round(x/mu/2)) for x in [.2+.01*i for i in range(60)]}):
        for B in [1.5+.25*i for i in range(40)]:
            if any(holds(mu, r[0]*f, q, B) for f in (.999, .97, .9, .7, .4, .1)):
                l = r[0]
                while l > 1e-18 and (holds(mu, l*.999, q, B) or any(holds(mu, l*f, q, B) for f in (.97, .9, .7, .4, .1))):
                    l = l*.999 if holds(mu, l*.999, q, B) else l*min(f for f in (.97, .9, .7, .4, .1) if holds(mu, l*f, q, B))
                if l < r[0]: r = (l, q, B)
            elif r[0] == 9.0:
                for t in range(700):
                    if holds(mu, 10**(-14+.02*t), q, B): r = (10**(-14+.02*t), q, B); break
    return r
print('h/J       small-source bound (q, B)            elementary bound   stated in the paper (q, B): holds, one tenth of it fails')
st = {.01: (9.6e-5, 18, 4.25), .005: (4.6e-7, 42, 4.25), .002: (1.9e-9, 106, 4.25), .001: (2.8e-11, 216, 4.25), .0005: (4.4e-13, 430, 4.25)}
ok = True
for h in (.02, .01, .0096, .005, .002, .001, .0005):
    mu = 2*h; r = best(mu); el = mu*mu/48/(M0-KAP); line = '%-9g ' % h
    line += ('%.2e (%d, %.2f)' % r if len(r) > 1 else 'gives nothing').ljust(36)+' %.2e' % el
    if h in st:
        l, q, B = st[h]; a = holds(mu, l, q, B); b = not any(holds(mu, l/10, 2*k, 1.5+.25*i) for k in range(1, 600) for i in range(40)); ok &= a and b
        line += '           %.1e (%d, %.2f): %s, %s' % (l, q, B, a, b)
    print(line)
print('RESULT DONE' if ok else 'RESULT BAD')
