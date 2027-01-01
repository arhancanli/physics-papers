#!/usr/bin/env python3
"""Arithmetic of the two tables: published H/D pairs against the floor, and the size of the heavy-isotope shift that would be required."""
import math
H, D = 1.00782503, 2.01410178; c = D/H; floor = 1/math.sqrt(c)
PAIRS = [  # name, T_c(H) in K, pressure in GPa, T_c(D), pressure
 ("H3S/D3S from elements 2020", 194., 155, 166., 157), ("H3S/D3S from H2S/D2S 2015", 195.8, 155, 146.6, 155), ("YH6/YD6 2021", 220., 183, 168., 173), ("YH6/YD6 2019", 224., 166, 170., 172),
 ("LaH10/LaD10", 249., 150, 180., 150), ("YH9/YD9", 243., 201, 172., 205), ("CeH9/CeD9", 82., 120, 58., 120), ("LaH10/LaDx 2018", 250., 170, 168., None), ("LaH11/LaD11 2018", 215., None, 140., 142), ("CeH9/CeD9, other cells", 57., 88, 35., 100), ("SrPdH3/SrPdD3", 2.1, None, 2.2, None)]
HEAVY = [("S 32 to 34", 31.97207, 33.96787), ("S 32 to 36", 31.97207, 35.96708), ("Ca 40 to 44", 39.96259, 43.95548), ("Ca 40 to 48", 39.96259, 47.95252), ("Ce 140 to 142", 139.90544, 141.90925), ("Ce 136 to 142", 135.90713, 141.90925)]
def exponent(r): return -math.log(r)/math.log(c)
def main():
    print("mass ratio D/H %.5f, floor %.5f (ratio 2: %.5f)" % (c, floor, 2**-.5))
    for n, a, pa, b, pb in PAIRS:
        r = b/a; x = exponent(r); print("PAIR %-26s %6.1f K at %s GPa, %6.1f K at %s GPa, ratio %.4f, exponent %.3f, mean heavy exponent at most %+.3f, T_c(D) minus floor %+.1f K" % (n, a, pa, b, pb, r, x, .5-x, b-a*floor))
    for n, m1, m2 in HEAVY:
        y = math.log(m2/m1); row = [math.exp((exponent(r)-.5)*y)-1 for r in (.68, .65, .60)]
        print("HEAVY %-14s ln(mass ratio) %.4f, least mean rise of T_c for r = .68 .65 .60: %.2f %.2f %.2f per cent, rise of 1 per cent needs r below %.3f" % ((n, y)+tuple(100*v for v in row)+(c**-(.5+math.log(1.01)/y),)))
    ok = abs(exponent(floor)-.5) < 1e-12 and exponent(.7) > .5 > exponent(.72); print("ok exponent and floor agree" if ok else "BROKEN")
    print("RESULT ALL PASSED" if ok else "RESULT FAILED")
if __name__ == "__main__": main()
