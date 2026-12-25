"""Section 9.5, no part of the proof: the frequency on the disk of radius 10 (Neumann condition) by a difference scheme of order 6 in r (class Disk of program1/spiral.py)
with 64 angles, for the steps 0.1, 0.0625, 0.05.   usage: python3 difference_scheme.py START.npz   (START.npz = data/start.npz, starting value)"""
import sys, os, resource, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "program1"))
from spiral import Disk
z = np.load(sys.argv[1]); p = (.8, .05, .03); U0 = z["U"]; h0 = float(z["h"]); N = int(z["N"]); k = float(z["k"]); be = float(z["be"]); OM = 1.3660379085573
r0 = (np.arange(len(U0))+.5)*h0; X = np.vstack([np.roll(U0[7::-1], N//2, axis=1), U0]); rx = np.r_[-r0[7::-1], r0]
def at(r):                                                 # local interpolation of degree 7 in r at fixed angle psi
    j = int(np.clip(np.searchsorted(rx, r)-4, 0, len(rx)-8)); t = rx[j:j+8]
    return np.array([np.prod([(r-t[l])/(t[n]-t[l]) for l in range(8) if l != n]) for n in range(8)])@X[j:j+8]
err = []
for h in (.1, .0625, .05):
    d = Disk(p, h, int(round(10/h)), N, k, be); U, om, ok = d.newton(np.array([at(r) for r in d.r]), float(z["om"]), it=25, verbose=False); err.append((h, om-OM))
    print("R=10 step %.4f omega %.9f  difference to 1.3660379085573: %.2e  converged %s  (%.0f MB)" % (h, om, om-OM, ok, resource.getrusage(resource.RUSAGE_SELF).ru_maxrss/2**(20 if sys.platform == "darwin" else 10)), flush=True)
print("RESULT observed orders %.2f %.2f" % tuple(np.log(err[i][1]/err[i+1][1])/np.log(err[i][0]/err[i+1][0]) for i in (0, 1)))
