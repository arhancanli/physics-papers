"""Ball arithmetic (python-flint) for every number in Section 2 of the paper.
 (1) I_d = (2/sqrt(pi)) int_0^oo (e^{-2x^2} I_0(2x^2))^d dx, d = 2, 3.   Tail x > X: (2 pi y)^{-1/2} - e^{-2y}/(2 pi y) <= e^{-y} I_0(y) <= (2 pi y)^{-1/2} (1 + (sqrt2-1)/(2y)) + e^{-y}/2.
 (2) kappa = f(q_d), f(q) = q e^{-G}/(1+G/2), G = V^{-1} sum_p 1/(1-q g_p) - 1, q_2 = 3/4, q_3 = 6/7, on tori of side L = 4, 6, 8. G decreases in L (Section 2), so these bounds hold for all larger L.
 (3) the table: lower bound for a relative twist pi and upper bound eps_L for a common twist."""
import sys, itertools
from flint import arb, acb, ctx
ctx.prec = 80
bad = 0
def need(name, cond):
    global bad
    print(("ok      " if cond else "FAILED  ") + name)
    bad += not cond
def I(d, X=20):
    f = lambda z, _: ((2*z*z).bessel_i(0)*(-2*z*z).exp())**d
    main = arb(0)
    for k in range(X):
        main += acb.integral(f, k, k+1).real
    # tail: with y = 2x^2 >= 2X^2 = Y the bound is <= (4 pi x^2)^{-1/2} c, c = 1 + (sqrt2-1)/(2Y) + sup_y sqrt(2 pi y) e^{-y}/2 (decreasing for y > 1/2)
    Y = arb(2*X*X)
    c = 1 + (arb(2).sqrt()-1)/(2*Y) + (2*arb.pi()*Y).sqrt()*(-Y).exp()/2
    tail = c**d*(4*arb.pi())**(-arb(d)/2)*arb(X)**(1-d)/(d-1)
    t0 = (4*arb.pi())**(-arb(d)/2)*arb(X)**(1-d)/(d-1)      # tail of the leading term (2 pi y)^{-d/2}
    low = 2/arb.pi().sqrt()*(main + t0*(1-(2*arb.pi()*Y)**(-arb(1)/2)*(-2*Y).exp())**d)
    return low, 2/arb.pi().sqrt()*(main + tail)
def cosines(L):
    return [(2*arb(k)/L).cos_pi() for k in range(L)]
def G(d, L, q):
    from collections import Counter
    # multiplicities of momenta up to order and sign
    c = cosines(L); m = Counter(tuple(sorted(min(k, L-k) for k in p)) for p in itertools.product(range(L), repeat=d))
    return sum((n/(1-q*sum((c[k] for k in p), arb(0))/d) for p, n in m.items()), arb(0))/L**d - 1
Q = {2: arb(3)/4, 3: arb(6)/7}
def kappa(d, L):
    g = G(d, L, Q[d]); return Q[d]*(-g).exp()/(1+g/2), g
Id = {}
for d, lo, hi in ((2, "0.64288", "0.64289"), (3, "0.45534", "0.45535")):
    a, b = I(d); Id[d] = (a, b)
    print(f"I_{d} in [{a.str(8)}, {b.str(8)}]")
    need(f"{lo} < I_{d} < {hi}", a > arb(lo) and b < arb(hi))
for d, v in ((2, "4.82"), (3, "9.64")):
    need(f"u/J < {v}: 1 - I_{d} (u/2J)^(1/2) > 0", 1 - Id[d][1]*(arb(v)/2).sqrt() > 0)
need("control: u/J = 4.85 is too large for d = 2", 1 - Id[2][0]*(arb("4.85")/2).sqrt() < 0)
need("control: u/J = 9.66 is too large for d = 3", 1 - Id[3][0]*(arb("9.66")/2).sqrt() < 0)
thr = {(2, 4): "15.3", (2, 6): "14.8", (2, 8): "14.7", (3, 4): "19.4", (3, 6): "18.7", (3, 8): "18.7"}
gap = {(2, 8): "7.4", (3, 8): "9.4", (2, 4): "7.7", (3, 4): "9.7"}
gst = {(2, 4): "0.25", (2, 8): "0.22", (3, 4): "0.22", (3, 8): "0.20"}
kap = {}
for (d, L), t in thr.items():
    k, g = kappa(d, L); kap[d, L] = (k, g)
    print(f"d={d} L={L}: G={g.str(6)} kappa={k.str(6)} 4d/kappa={(4*d/k).str(6)} 2d/kappa={(2*d/k).str(6)}")
    need(f"d={d}, all L >= {L}: 4d/kappa < {t}", 4*d/k < arb(t))
    if (d, L) in gap: need(f"d={d}, all L >= {L}: 2d/kappa < {gap[d, L]}", 2*d/k < arb(gap[d, L]))
    if (d, L) in gst: need(f"d={d}, all L >= {L}: G < {gst[d, L]}", g < arb(gst[d, L]))
need("control: 4d/kappa < 14.5 is refused (d = 2, L = 8)", not (4*2/kap[2, 8][0] < arb("14.5")))
print("table: u = J = 1, relative twist pi, common twist, U_c/(t_1+t_2) = 40 and 100 with t_1+t_2 = 1")
def S(d, L):      # V^{-1} sum_{p != 0} lambda_p^{-1/2}, first momentum shifted by pi/L
    c = [2-2*x for x in cosines(L)]; s = [2-2*((2*arb(k)+1)/L).cos_pi() for k in range(L)]
    tot = arb(0)
    from collections import Counter
    m = Counter(tuple(sorted(min(k, L-k) for k in p)) for p in itertools.product(range(L), repeat=d-1))
    for i in range(L):
        for p, n in m.items():
            if i == 0 and not any(p): continue
            tot += n/(s[i] + sum((c[k] for k in p), arb(0))).sqrt()
    return tot/L**d
want = {(2, 16): ("1.44", "1.3e-4", "1.4e-10"), (2, 32): ("1.45", "5.3e-11", "2.6e-23"), (3, 16): ("36.1", "0.079", "8.5e-8"), (3, 32): ("72.5", "3.2e-6", "1.5e-18")}
r = arb(1)/2
for (d, L), (lo, e_a, e_b) in want.items():
    s = S(d, L); n = 1 - r.sqrt()*s; l = 2-2*(arb(1)/L).cos_pi(); low = n*n*l*L**d/2 - r.sqrt()*arb.pi()/L
    k, g = kap[d, 8]; e = lambda U: U*g/2*arb(L)**d*(4*d/(k*U))**L
    print(f"d={d} L={L}: n_L={n.str(5)} relative >= {low.str(6)}; common <= {e(40).str(4)} (U_c=40), {e(100).str(4)} (U_c=100)")
    need(f"d={d} L={L}: relative >= {lo}, common <= {e_a}, {e_b}", low > arb(lo) and e(40) < arb(e_a) and e(100) < arb(e_b))
print("RESULT ok" if bad == 0 else "RESULT failed")
sys.exit(bad != 0)
