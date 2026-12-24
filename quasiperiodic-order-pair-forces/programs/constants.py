"""Constants of the paper for V(r) = g^r / r^s and J = q |V| (floating point, not certified).
C2 is computed twice: by formula (2.6) and as the largest quotient for r <= 150; eps by the closed formula (2.3) and by direct summation."""
import math
li = lambda s, x: sum(x**k / k**s for k in range(1, 20000))

def small(beta, J, nV):
    delta = 2 * math.exp(-beta * (J/2 - nV)); u = 36 * delta**2
    if u >= .98:
        return None
    eps = u*u*(2+u) / (18*(1-u)**4)
    direct = sum(m*m/16 * (m/2-1) * (6*delta)**m / 9 for m in range(4, 4000, 2))
    assert abs(direct/eps - 1) < 1e-9
    eps1 = 9*delta**4 / (1 - 9*delta**2)**2
    return delta, eps1, eps

print("  g    s   q    |V|     C2 (2.6)  C2 numer.  beta0   beta0*J   delta     eps1      eps")
for g, s, q in [(.5, 2, 4), (.5, 2, 3), (.5, 2, 10), (.25, 2, 4), (.8, 2, 4), (.5, 3, 4)]:
    V = lambda r: g**r / r**s
    nV = li(s, g); J = q*nV
    C2 = 2**s * (li(s, 1.0) + 1/19999) + 2*li(s, g*g)      # the term 1/19999 bounds the tail of zeta(s), s >= 2
    num = max(sum(V(abs(w))*V(abs(r-w)) for w in range(-200, 201+r) if w not in (0, r)) / V(r) for r in range(1, 151))
    assert num <= C2
    ok = lambda b: (lambda c: c is not None and c[2]*(1 + 2*b*C2) < (1-g)**4)(small(b, J, nV))
    lo, hi = .01, 1.0
    while not ok(hi):
        hi *= 2
    for _ in range(60):
        mid = (lo+hi)/2
        lo, hi = (lo, mid) if ok(mid) else (mid, hi)
    assert all(ok(hi*(1 + k/50)) for k in range(1, 500))
    delta, eps1, eps = small(hi, J, nV)
    print(f"{g:5.2f} {s:3d} {q:3d} {nV:8.4f} {C2:9.3f} {num:9.3f} {hi:8.3f} {hi*J:8.2f}  {delta:.5f}  {eps1:.2e}  {eps:.2e}")
print("One plane alone orders at beta J = ln(1+sqrt 2) =", round(math.log(1+math.sqrt(2)), 4))
print("RESULT DONE")
