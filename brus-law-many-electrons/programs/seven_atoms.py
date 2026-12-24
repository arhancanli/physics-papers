"""The lattice ball with seven atoms, all p states, up to 802,816 basis states: E = E_1 - E_0 against inf spec(h_2 - lambda^2 P), Models A and B.
Also repeats four_atoms.py through the reduction of Section 2 as a check.   usage: seven_atoms.py PATH_OF_lanczos_ball"""
import os, subprocess, sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from pair_formulas import Atoms, lowest
import four_atoms

EXE = sys.argv[1]
def energy(at, model, lam):
    args = [EXE, model] + [repr(v) for v in (at.te, at.th, at.omega, at.d, at.v0, lam)] + [str(at.n)] + [str(int(c)) for s in at.X for c in s]
    e, size, steps = subprocess.run(args, capture_output=True, text=True, check=True).stdout.split(); return float(e), int(size)
bad = 0
for model in "AB":
    lam = 0.3; a = energy(four_atoms.AT, model, lam)[0] - energy(four_atoms.AT, "0", lam)[0]; b = four_atoms.ground(model, 1, lam)[0] - four_atoms.ground(model, 0, lam)[0]
    bad = max(bad, abs(a - b)/1e-9); print(f"reduction, four atoms, Model {model}, lambda 0.3: {a:.12f} (pair and atoms)  {b:.12f} (all electrons)", flush=True)
ball = Atoms([(0, 0, 0), (1, 0, 0), (-1, 0, 0), (0, 1, 0), (0, -1, 0), (0, 0, 1), (0, 0, -1)], te=1.0, th=0.5, omega=20.0, d=1.3, v0=0.7)
P = {"A": ball.P_A(), "B": ball.P_B()}
for lam in (0.05, 0.1, 0.2, 0.4, 0.8):
    e0 = energy(ball, "0", lam)[0]; line = f"ball of 7 atoms lambda {lam:4.2f} E_0 {e0:.9f}"
    for model in "AB":
        e1, size = energy(ball, model, lam); E = e1 - e0; c = (E - lowest(ball.h2(lam) - lam**2*P[model]))/lam**3; bad = max(bad, abs(c)/3)
        line += f" | {model}: E {E:.9f} (E-E_2b)/lambda^2 {(E - lowest(ball.h2(lam)))/lam**2:+.6f} (E-inf spec)/lambda^3 {c:+.5f}"
    print(line, flush=True)
print("RESULT", "PASSED" if bad < 1 else "FAILED", f"basis states {size}")
