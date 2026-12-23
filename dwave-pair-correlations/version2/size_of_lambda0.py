"""Section 6.3: necessary conditions on lambda of the proof as printed, most favourable constants.  Plain floating point, an illustration.   python size_of_lambda0.py"""
import math
for Q in (1, 2):
    q = 7 + 18000 * (Q + 1)
    y = 10.0
    for _ in range(300): y = 0.5 * ((q - 7) * y) ** (1 / 3) * math.log(2 * y)          # (2y/ln 2y)^3 >= (q-7) y, y = ln(1/lambda): condition 2 e(eps) <= chi with c = 1
    print("Q=%d: q=%d; additive error: -log10(lambda) >= %.0f" % (Q, q, y / math.log(10)))
    for step, bonds in ((1, q // 3 // 2), (2, (q - 4) // 2)):                          # step 1: lambda^3 per contact, every bond used twice; step 2: terms of order lambda^(2n+4) on n bonds
        x = 10.0
        for _ in range(300): x = bonds * math.log(x)                                   # x = ln(1/eps) with x/ln x = bonds: the term fits into a box of side b, eps >= lambda^2
        print("   chains of step %d, %d bonds: box: -log10(lambda) >= %.0f; weights b^(8b) <= eps^(-1/3): >= %.0f" % (step, bonds, x / 2 / math.log(10), 24 * bonds * math.log(bonds) / 2 / math.log(10)))
print("RESULT size_of_lambda0 OK")
