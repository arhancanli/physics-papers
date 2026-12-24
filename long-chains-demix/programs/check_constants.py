"""The constants of the demixing theorem and of its version with isolated vacancies, on a grid of (N, s), in double precision;
also the entries of the table and the numbers quoted in the text. Python 3.9+, no packages."""
import math, sys
ln, lg = math.log, math.log2
q0 = 2e-8
def needed(s, N, vac=False, R=None):
    """chi for which both summands of the block estimate are q0; R = side parameter of the box"""
    R = R or math.floor(s * s); n = 24 * R * R + 2; m = math.floor(lg(n)); h = (R - 1) // (2 * m)
    if h < 1: return math.inf, math.inf
    tA = ln((2 * R - 1) ** 3 / (q0 * N)) / (s / 2 if vac else s); tB = ln(2 * n / q0) / ((1 if vac else 3) * h)
    return 2 * (tA + tB), 2 * s * tB
bad = pts = 0; gap = gapv = math.inf; big = 0
for i in range(0, 241):
    s = 300 * 1.1 ** i
    for j in range(0, 21):                                     # N from s/4.2 (more than any chain allows) to (s/3)^(3/2)
        lo, hi = s / 4.2, (s / 3) ** 1.5; N = lo * (hi / lo) ** (j / 20); pts += 1
        a, b = needed(s, N); c, d = needed(s, N, True)
        g = 12 * ln(s) - 2 * ln(N) + 48 - s * a; gv = 24 * ln(s) - 4 * ln(N) + 105 - s * c
        gap = min(gap, g); gapv = min(gapv, gv); big = max(big, b); bad += (g < 0) + (gv < 0)
print(f"closed forms against the proof on {pts} points (s from 300 to {300*1.1**240:.1e}): violations {bad}; smallest reserve {gap:.3f} and {gapv:.3f} (vacancies); largest 2 s t_B {big:.3f}")
s = 300.0; F = 2 / 3 * (4 * ln(s) + 21.61) * (8 * lg(s) + 9.18) / (s - (8 * lg(s) + 11.18) / s)
print(f"bound for 2 s t_B at s = 300: {F:.4f} (text: 7.42)"); bad += F > 7.42
q = 4e-8; y = 7 * q ** .25; tot = (q + 4 / 49 * sum(n * y ** n for n in range(4, 300))) / q
print(f"block argument: y = {y:.5f}, (1 - theta)/q <= {tot:.2f} (text: 900), 1 - 450 q = {1-450*q:.6f}"); bad += tot > 900
v = 0
for k in range(0, 700):
    N = 1000 * 1.05 ** k; s = 3 * N ** (2 / 3); v += (12 * ln(s) - 2 * ln(N) + 48) / s > (2 * ln(N) + 20.4) / N ** (2 / 3)
    v += (24 * ln(s) - 4 * ln(N) + 105) / s > (4 * ln(N) + 43.8) / N ** (2 / 3)
for k in range(0, 900):
    N = 150 * 1.04 ** k; s = 2 * N + 1; v += (12 * ln(s) - 2 * ln(N) + 48) / s > (5 * ln(N) + 28.2) / N
print("simplified forms: violations", v); bad += v
print("N, mixing below 1/(2N+1), parallel rods above 2 ln 3/N, staircase chains and rods above (5 ln N + 28.2)/N, every packing above (2 ln N + 20.4)/N^(2/3)")
for e in (3, 4, 6, 9):
    N = 10 ** e; print(f"10^{e}  {1/(2*N+1):.3e}  {2*ln(3)/N:.3e}  {(5*ln(N)+28.2)/N:.3e}  {(2*ln(N)+20.4)/N**(2/3):.3e}   factor N chi for staircases {5*ln(N)+28.2:.1f}")
def best(s, N): return min(needed(s, N, False, int(s * 10 ** (.02 * k)))[0] for k in range(1, 250))
print("with the best box size in the same proof:", "; ".join(f"N=10^{e}: staircases {best(2*10**e+1, 10**e)*10**e/ln(10**e):.2f} ln N/N, every packing {best(3*10**(2*e/3), 10**e)*10**(2*e/3)/ln(10**e):.2f} ln N/N^(2/3)" for e in (3, 4, 6, 9)))
print(f"cubes: 2 artanh(1/5) = ln(3/2) = {ln(1.5):.4f}, ln(1+sqrt 2) = {ln(1+math.sqrt(2)):.4f}; plane: 4 artanh(1/2) = 2 ln 3 = {2*ln(3):.4f}")
print("RESULT", "ALL CONSTANTS AS IN THE TEXT" if not bad else "PROBLEM"); sys.exit(1 if bad else 0)
