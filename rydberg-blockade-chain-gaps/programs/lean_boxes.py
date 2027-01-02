# Every line of cells.txt lies inside the boxes of Theorem 3 (proved in Lean: lean/TwoLevel/Statement.lean, MainStatement). Exact fractions, no rounding.
# One level: p, q <= 1/10 gives the gap 3/(5b) on every ring N >= 2L. Two levels: five numbers <= 3/1000 give E_2 - E_1 >= 2/(5b) and E_1 - E_0 <= exp(-N/(10L))/(8b) for even N >= 2L.
import sys
from fractions import Fraction as F
bad = 0; n = {"D": 0, "O": 0}; top = {"D": F(0), "O": F(0)}; gap = {}; pre = F(0); rate = 0; cover = {}
for line in open(sys.argv[1] if len(sys.argv) > 1 else "cells.txt"):
    if line.startswith("#") or not line.strip(): continue
    w = line.split(); m, L, b, a, c = w[0], int(w[1]), F(w[2]), F(int(w[3]), 16384), F(int(w[4]), 16384); z = [F(x) for x in w[5:-1]]
    n[m] += 1; top[m] = max(top[m], *z); bad += L % 2 or L < 2 or b <= 0 or len(z) != (2 if m == "D" else 5) or a >= c
    bad += max(z) > (F(1, 10) if m == "D" else F(3, 1000)); g = (F(3, 5) if m == "D" else F(2, 5)) / b; gap[m] = min(gap.get(m, g), g)
    if m in cover and cover[m][1] != a: bad += 1                                          # a hole
    cover[m] = (cover[m][0] if m in cover else a, c)
    if m == "O": pre = max(pre, 1 / (8 * b) / max(F(1), a)); rate = max(rate, 10 * L)
bad += pre * 160 > 1 + F(1, 10 ** 12) or rate > 180                                          # b is printed with 17 digits
for m, t in (("D", "one level, box 1/10"), ("O", "two levels, box 3/1000")):
    print(f"{t}: {n[m]} cells, De/Om from {float(cover[m][0]):.5f} to {float(cover[m][1]):.5f}, largest number {float(top[m]):.5f}, gap by the theorem in Lean >= {float(gap[m]):.4f} Om")
print(f"two levels: E_1 - E_0 <= {float(pre):.6f} max(Om, De) exp(-N/{rate}) for every even N >= 2L (1/160 = {1/160})")
print("RESULT lean boxes:", sum(n.values()), "cells, wrong", int(bad), "OK" if not bad else "FAIL"); sys.exit(bool(bad))
