"""A one-dimensional toy, NOT covered by the theorem (floating point):
   i d/dt chi = ( p^2 - a sin(t) p - b/sqrt(y^2+1) ) chi,
split-step Fourier method with an absorbing layer. Start: ground state without field.
Printed: probability in |y| < 10, averaged over one period, after the given number of periods."""
import resource
import sys
import numpy as np


def run(a, b, L, n, marks, steps=160, inner=0.34):
    y = (np.arange(n) - n / 2) * L / n
    k = 2 * np.pi * np.fft.fftfreq(n, L / n)
    dt = 2 * np.pi / steps
    V = -b / np.sqrt(y * y + 1)
    f = np.exp(-abs(y)) + 0j
    d = 0.02
    ev, ek = np.exp(-d * V / 2), np.exp(-d * k * k)
    for _ in range(4000):
        f = ev * np.fft.ifft(ek * np.fft.fft(ev * f))
        f /= np.sqrt((abs(f)**2).sum() * L / n)
    mask = np.exp(-dt * np.clip((abs(y) - inner * L) / (0.16 * L), 0, 1)**2 * 1.5)
    e = np.exp(-1j * dt * V / 2)
    prop = [np.exp(-1j * (dt * k * k - a * (np.cos(j * dt) - np.cos((j + 1) * dt)) * k)) for j in range(steps)] if n <= 4096 else None
    ball = abs(y) < 10
    out = []
    for per in range(max(marks) + 1):
        s = 0.0
        for j in range(steps):
            p = prop[j] if prop else np.exp(-1j * (dt * k * k - a * (np.cos(j * dt) - np.cos((j + 1) * dt)) * k))
            f = e * np.fft.ifft(p * np.fft.fft(e * f)) * mask
            s += (abs(f[ball])**2).sum() * L / n / steps
        if per in marks:
            out.append(s)
    return out


if __name__ == "__main__":
    full = "full" in sys.argv[1:]
    marks = (0, 60, 120, 240) if full else (0, 30, 60)
    print("periods:", marks)
    for b in (0.8, 1.6):
        for a in (0.5, 2.0, 5.0):
            v = run(a, b, 640.0, 4096, marks)
            print(f"b={b} a={a}: " + "  ".join(f"{x:.1e}" for x in v), flush=True)
    if full:
        marks = (0, 60, 120, 180, 240, 300, 360, 420, 480, 540, 600)
        print("the case without clear decay, longer run in two boxes; periods:", marks)
        for L, n in ((640.0, 4096), (1280.0, 8192)):
            v = run(0.5, 1.6, L, n, marks)
            print(f"b=1.6 a=0.5 box={L:.0f}: " + "  ".join(f"{x:.3f}" for x in v), flush=True)
    print("memory %d MB" % (resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6))
    print("RESULT ok")
