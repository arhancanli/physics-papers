# Which density does the proof of Theorem 1.4 ask for?  Order of magnitude, not a proved bound: every constant that the text does not compute is set to one.
# The text asks for N >= 16 N0 E s (Lemma 5.7), 2 * 8^d * N^3 * delta <= 1 (same lemma), and an error delta that is at best a constant times n^(-1/2) (Lemma 5.6).
# n = lambda * l0^d, l0 = 1/(4 sqrt d); E s = l0^(-d) (2 pi)^(d/2) p0 (1+d); strands per junction = (2 pi)^(d/2) p0 lambda.
from math import pi, sqrt, log10
p0 = 0.9
for d in (2, 3):
    l0 = 1 / (4 * sqrt(d)); deg1 = (2 * pi) ** (d / 2) * p0; Es = deg1 * (1 + d) / l0 ** d
    for name, N in (("N = 3^d only", 3 ** d), ("N = 16 E s  ", 16 * Es)):
        n = (2 * 8 ** d * N ** 3) ** 2; print(f"d={d} {name}: n >= 10^{log10(n):.1f} junctions per tile, {'10^%.1f' % log10(n / l0 ** d * deg1)} strands at each junction")
print("RESULT ok (orders of magnitude, constants that are not computed set to one; not a proved bound)")
