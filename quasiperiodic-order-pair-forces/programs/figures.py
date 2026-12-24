"""Data of Figures 2 and 4: a balanced sequence of density 1/golden ratio and its diffraction peaks.
The amplitudes are computed twice: by the formula |sin(pi m rho)|/(pi |m|) and by summing over a finite stack of N planes."""
import cmath, math
rho = (math.sqrt(5) - 1) / 2
a = 0.31
eta = lambda z: math.floor((z+1)*rho + a) - math.floor(z*rho + a)
N = 28657
seq = [eta(z) for z in range(N)]
pre = [0]
for x in seq:
    pre.append(pre[-1] + x)
for w in (1, 2, 3, 5, 8, 21, 100, 987):                       # balanced: windows of length w hold two values only
    vals = {pre[i+w] - pre[i] for i in range(N - w)}
    assert max(vals) - min(vals) <= 1
c = lambda m: rho if m == 0 else abs(math.sin(math.pi*m*rho)) / (math.pi*abs(m))
worst = 0
for m in list(range(0, 35)) + [55]:
    num = abs(sum(cmath.exp(-2j*math.pi*m*rho*z) for z in range(N) if seq[z])) / N
    worst = max(worst, abs(num - c(m)))
print(f"density of full planes {pre[-1]/N:.6f}, 1/golden ratio {rho:.6f}; largest |sum over {N} planes - formula| = {worst:.1e}")
off = abs(sum(cmath.exp(-2j*math.pi*0.4*z) for z in range(N) if seq[z])) / N
print(f"away from the peaks, k = 0.4: {off:.1e}")
print("planes 0..54:", "".join(map(str, seq[:55])))
peaks = sorted(((m*rho) % 1, (c(m)/rho)**2, m) for m in range(-60, 61))
print("FIG2 (k/2pi, |a|^2/rho^2) with intensity > 0.0004:")
print(" ".join(f"({k:.4f},{i:.4f})" for k, i, m in peaks if i > 4e-4), "(1,1)")
print("labels:", " ".join(f"m={m}:{k:.4f}" for k, i, m in peaks if i > 0.02))
out = []
for m in range(-13, 14):
    for l in range(-13, 14):
        for u in (0, 1):
            for v in (0, 1):
                k1, k2 = (m*rho) % 1 + (u if m == 0 else 0), (l*rho) % 1 + (v if l == 0 else 0)
                if (m and u) or (l and v):
                    continue
                r = c(m)*c(l) / rho**2
                if r > 0.012:
                    out.append((k1, k2, r))
print("FIG4", len(out), "peaks (k1/2pi, k2/2pi, radius = |a|/rho^2):")
print(" ".join(f"{x:.4f}/{y:.4f}/{r:.3f}" for x, y, r in out))
print("RESULT", "PASSED" if worst < 2e-4 and off < 1e-3 else "FAILED")
