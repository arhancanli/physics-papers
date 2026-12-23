"""Part 4. Runs both diagonalisation programs on the same clusters, compares the two lowest levels and the gap with the bounds.
Bounds (two dimensions, spin one, mu = 128 e^4 J, w(0) = 2, M <= 5.05 for w, and M <= 4.2 for w_1 with w_1(0) = 1.616):
   b1 = 1 - 3 mu - (1/2) sqrt(5.05 lam mu),   b2 = 1 - (3 + 4.2/3.84) mu   for every lam >= 0.
Option --control: the sign of the long-range term is reversed (attraction); the bounds must then be violated.
Options --size=4x2 and --J=0.05 restrict the run to one cluster and one hopping (used for the clusters 4x2 and 3x3)."""
import sys, math
import part2_ed_operators as A, part3_ed_configurations as B
sign = -1.0 if "--control" in sys.argv else 1.0
opt = dict(a[2:].split("=") for a in sys.argv[1:] if "=" in a)
sizes = [tuple(map(int, opt["size"].split("x")))] if "size" in opt else [(2, 1), (2, 2), (3, 2)]
hoppings = [float(opt["J"])] if "J" in opt else [1e-5, 0.05, 0.2]
bad = worst = 0; print("cluster  J       lam     gap(A)        gap(B)        b1      b2      bound holds")
for J in hoppings:
    for lam in (0.1, 1.0, 10.0):
        for Lx, Ly in sizes:
            a = A.levels(Lx, Ly, J, sign * lam, 2.0); b = B.levels(Lx, Ly, J, sign * lam, 2.0)
            worst = max(worst, abs(a[0] - b[0]), abs(a[1] - b[1])); mu = 128 * math.exp(4) * J
            b1 = 1 - 3 * mu - .5 * math.sqrt(5.05 * lam * mu); b2 = 1 - (3 + 4.2 / 3.84) * mu; g = a[1] - a[0]
            applies = max(b1, b2) > 0; holds = bool(g >= max(b1, b2) - 1e-9) if applies else None
            bad += holds is False
            f = lambda v: f"{v:7.4f}" if v > 0 else "   -   "
            print(f"{Lx}x{Ly}  {J:7.0e} {sign*lam:6.1f}  {g:12.9f}  {b[1]-b[0]:12.9f}  {f(b1)} {f(b2)} {'not covered' if holds is None else holds}", flush=True)
ok = worst < 1e-8 and bad == 0
print(f"largest difference of the two programs {worst:.1e}; violations {bad}")
print("RESULT part4", "PASS" if ok else "FAIL"); sys.exit(0 if ok else 1)
