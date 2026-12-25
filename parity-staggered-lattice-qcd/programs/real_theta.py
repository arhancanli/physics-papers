"""Test of the inequality of Proposition 1.4 on random symmetric distributions (floating point; this does not verify the proof).
f(z) = sum_k p_k cosh(z x_k), n = 1:  mean of -log|f(i th)| over |th| <= r  against  3 log f(6 r).
Also f(z) = cosh(M n z): two ordered phases. The left side is small although log f is of order n."""
import sys
import numpy as np
rng = np.random.default_rng(int(sys.argv[1]) if len(sys.argv) > 1 else 1); worst = 0.; ok = True
def sides(p, x, r, n=400001):
    th = (np.arange(n) + .5) / n * r; f = np.zeros(n)
    for a, b in zip(p, x): f += a * np.cos(th * b)
    return -np.log(np.maximum(abs(f), 1e-300)).mean(), 3 * (np.logaddexp.reduce(np.log(p) + abs(x) * 6 * r + np.log1p(np.exp(-2 * abs(x) * 6 * r)) - np.log(2)))
for case in range(120):
    k = rng.integers(1, 7); p = rng.dirichlet(np.ones(k) * rng.choice([.2, 1., 5.])) + 1e-12; p /= p.sum(); x = rng.normal(size=k) * rng.choice([.1, 1., 10.])
    for r in (.03, .3, 1., 3., 10.):
        a, b = sides(p, x, r); worst = max(worst, a / b); ok = ok and a <= b * (1 + 1e-9)
print(f"600 cases: largest ratio left/right {worst:.4f}")
for n in (10, 100, 1000):
    a, b = sides(np.array([1.]), np.array([float(n)]), .5); print(f"cosh(n z), n={n}, r=1/2: mean energy per site at real theta {a/n:.5f} (log 2/n = {np.log(2)/n:.5f}); pressure at 6r: {b/3/n:.3f}")
print("RESULT ok" if ok else "RESULT FAIL")
